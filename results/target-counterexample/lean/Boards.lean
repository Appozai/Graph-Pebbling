import Routes
open GraphPebbling.Core
namespace Five
open V
set_option maxHeartbeats 1400000
variable {A B C : Board V} {x y : V} {d k n m : Nat}
theorem play_add (p : Delivers G A x n) (q : Delivers G B x m) :
    Delivers G (addBoard A B) x (n+m) :=
  (delivers_split ..).mpr ⟨A,B,leBoard_refl _,p,q⟩
theorem play_after (h : CoversDist G A B) (p : Delivers G B x n) : Delivers G A x n := by
  obtain ⟨D,s,t⟩ := h
  obtain ⟨E,u,v⟩ := delivers_mono G t p
  exact ⟨E,reach_trans s u,v⟩
theorem stay (h : k ≤ B x) : Delivers G B x k := ⟨B,.refl _,h⟩
theorem push (p : Delivers G B x n) (e : W x y d) (h : k * 2^d ≤ n) :
    Delivers G B y k := by
  obtain ⟨E,r,s⟩ := p
  obtain ⟨f,u,v⟩ := e
  have a := Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by decide : 0 < 2) u)
  obtain ⟨F,t,j⟩ := delivers_of_walkLen G v (Nat.le_trans a (Nat.le_trans h s))
  exact ⟨F,reach_trans r t,j⟩

theorem gather (p : ∀ v, 0 < B v → W v x d) :
    ∃ k, Delivers G B x k ∧ mass G B ≤ (k+340)*2^d := by
  let cut (l : List V) : Board V := fun v => if v ∈ l then B v else 0
  have aux (l : List V) (nd : l.Nodup) :
      ∃ k, Delivers G (cut l) x k ∧ total l B ≤ (k+l.length)*2^d := by
    induction l with
    | nil => exact ⟨0,stay (Nat.zero_le _),by simp [total]⟩
    | cons v l ih =>
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
      obtain ⟨k,t,u⟩ := ih nd
      let a := B v / 2^d
      have w : Delivers G (single v (B v)) x a := by
        by_cases b : 0 < B v
        · exact push (stay (by simp [single] : B v ≤ single v (B v) v)) (p v b)
            (Nat.div_mul_le_self _ _)
        have z : B v = 0 := by omega
        apply stay; simp [a,z]
      have j : addBoard (single v (B v)) (cut l) = cut (v::l) := by
        funext i; by_cases h : i=v
        · subst i; simp [cut,single,addBoard,ne]
        simp [cut,single,addBoard,h]
      refine ⟨a+k,j ▸ play_add w t,?_⟩
      have z := Nat.mod_lt (B v) (Nat.pow_pos (by decide : 0 < 2) (n:=d))
      have s : B v % 2^d + a * 2^d = B v := by
        rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
      simp only [total,List.length_cons,Nat.add_mul,Nat.one_mul] at u ⊢
      omega
  obtain ⟨k,t,u⟩ := aux G.verts G.nodup
  have eq : cut G.verts = B := by funext v; simp [cut,G.complete v]
  rw [eq] at t
  exact ⟨k,t,Nat.le_trans u (Nat.mul_le_mul_right _ (Nat.add_le_add_left small k))⟩

def pack (f : I → Board V) := addBoard (addBoard (addBoard (addBoard
    (f 0) (f 1)) (f 2)) (f 3)) (f 4)
theorem mass_pack (f : I → Board V) : mass G (pack f) = five (fun i => mass G (f i)) := by
  simp only [pack,five,mass_add]
theorem pack_covers {f g : I → Board V} (p : ∀ i, CoversDist G (f i) (g i)) :
    CoversDist G (pack f) (pack g) :=
  coversDist_add G (coversDist_add G (coversDist_add G (coversDist_add G
    (p 0) (p 1)) (p 2)) (p 3)) (p 4)
theorem pack_play {f : I → Board V} {a : I → Nat} (p : ∀ i, Delivers G (f i) x (a i)) :
    Delivers G (pack f) x (five a) :=
  play_add (play_add (play_add (play_add (p 0) (p 1)) (p 2)) (p 3)) (p 4)

def pile (f : I → Nat) := pack fun i => single (line i 59) (2*f i)
theorem pile_le {f g h : I → Nat} (p : ∀ i, f i + g i ≤ h i) :
    leBoard (addBoard (pile f) (pile g)) (pile h) := by
  intro v
  have a (i : I) : single (line i 59) (2*f i) v + single (line i 59) (2*g i) v ≤
      single (line i 59) (2*h i) v := by
    have := p i; unfold single; split <;> omega
  have e := a 0; have b := a 1; have c := a 2; have d := a 3; have t := a 4
  simp only [pile,pack,addBoard]; omega
theorem five_cases : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide

def portion (B : Board V) (i : I) : Board V := fun v => if bucket v = some i then B v else 0
def bottom (B : Board V) := pack (portion B)
def rest (B : Board V) : Board V := fun v => if bucket v = none then B v else 0
theorem partition (B : Board V) : addBoard (bottom B) (rest B) = B := by
  funext v
  cases h : bucket v with
  | none => simp [rest,bottom,portion,pack,addBoard,h]
  | some i =>
    rcases five_cases i with rfl|rfl|rfl|rfl|rfl <;>
      simp [rest,bottom,portion,pack,addBoard,h,show (0:I) ≠ 1 by decide] <;> decide
theorem bottom_le (B : Board V) : leBoard (bottom B) B := by
  intro v; have e := congrFun (partition B) v; unfold addBoard at e; omega

theorem make_tokens (h : 12*K + 2^56 ≤ mass G (bottom B)) :
    ∃ f : I → Nat, CoversDist G (bottom B) (pile f) ∧ 8 ≤ five f := by
  have arm (i : I) : ∃ a : Nat,
      CoversDist G (portion B i) (single (line i 59) (2*a)) ∧
      mass G (portion B i) ≤ (a+1)*K + 340*2^24 := by
    obtain ⟨k,p,r⟩ := gather (B:=portion B i) (x:=line i 24) (d:=24) (by
      intro v m; unfold portion at m; split at m
      · exact low_site (by assumption)
      · contradiction)
    let q := k / 2^36
    have qa : q * 2^36 ≤ k := Nat.div_mul_le_self _ _
    have qb : k % 2^36 + 2^36*q = k := Nat.mod_add_div _ _
    have qc : k % 2^36 < 2^36 := Nat.mod_lt _ (by decide)
    generalize k % 2^36 = m at qb qc
    have h1 : (2*q)*2^35 ≤ k := by
      rwa [Nat.mul_comm 2 q,Nat.mul_assoc,show 2*2^35=(2:Nat)^36 by decide]
    refine ⟨q,delivers_iff_coversDist_single.mp (push p (climb i 24 59 (by decide)) h1),?_⟩
    have u : k ≤ (q+1)*2^36 := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm q,Nat.add_comm]
      exact qb ▸ Nat.add_le_add_right (Nat.le_of_lt qc) _
    apply Nat.le_trans r
    rw [Nat.add_mul k,←show 2^36*2^24=K by decide,←Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ u) _
  let f (i : I) := (arm i).choose
  have e (i : I) := (arm i).choose_spec
  refine ⟨f,pack_covers (fun i => (e i).1),?_⟩
  have b (i : I) : mass G (portion B i) ≤ (f i+1)*K + 340*2^24 := (e i).2
  have a := b 0; have c := b 1; have d := b 2; have g := b 3; have t := b 4
  rw [bottom,mass_pack] at h
  simp only [five] at h ⊢; unfold K at *; omega
end Five
