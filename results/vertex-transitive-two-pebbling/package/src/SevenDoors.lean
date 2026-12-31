import SevenWeb

/-! # Doors, and joined full groups with exactly eight pairs
    A door is an empty neighbour of the root. `doors_half`: if every win inside `C` costs nine or more and no
    pile is next to an even site, `C` has at least half as many doors as pairs.
    `joined_only_eight`: together with the private empty sites of `SevenWeb`, a counterexample as in `LossCore`
    with eight or more pairs in which two full groups are joined by odd sites has exactly eight pairs. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- Sort a sum by the value of `g`. -/
theorem total_sort (f : V → Nat) (g : V → V) : ∀ L : List V,
    total L f = total G.verts fun w => total L fun x => if g x = w then f x else 0
  | [] => by
    have : ∀ M : List V, total M (fun _ : V => 0) = 0 := by
      intro M
      induction M with
      | nil => rfl
      | cons a M ih => simp only [total,ih]
    simp only [total,this]
  | x :: L => by
    simp only [total]
    rw [total_add,← total_sort f g L]
    have e : (fun w => if g x = w then f x else 0) = single (g x) (f x) := by
      funext w
      by_cases h : g x = w
      · simp [single,h]
      · have : ¬ w = g x := fun e => h e.symm
        simp [single,h,this]
    have := mass_single G (g x) (f x)
    rw [e]; unfold mass at this; omega

/-- Pairs next to one site all arrive there. -/
theorem gather_pairs {h : V} : ∀ n, ∀ U : Board V, mass G U = n → (∀ x, 1 ≤ U x → G.adj x h) →
    Delivers G (fun x => 2 * U x) h n := by
  intro n
  induction n with
  | zero => intro U _ _; exact ⟨_,.refl _,Nat.zero_le _⟩
  | succ n ih =>
    intro U m near
    obtain ⟨x,hx⟩ : ∃ x, 1 ≤ U x := by
      apply Classical.byContradiction
      intro no
      have z : U = sg [] := by
        funext x
        have : ¬ 1 ≤ U x := fun h => no ⟨x,h⟩
        simp only [sg,List.count_nil]; omega
      have := mass_sg (G := G) ([] : List V)
      rw [← z] at this; simp at this; omega
    have d := mass_drop (G := G) hx
    have rest := ih (drop U x) (by omega) (fun y hy => near y (Nat.le_trans hy (drop_le y)))
    refine dmono (fun y => ?_) (delivers_plus rest (move_one (k := 1) (near x hx) (lone x 2)))
    have e := congrFun (drop_add hx) y
    by_cases c : y = x
    · subst c; simp only [addBoard,single,if_true] at *; omega
    · simp only [addBoard,single,if_neg c] at *; omega

/-- An empty neighbour of the root. -/
def Exit (G : Graph V) (r : V) (C : Board V) (w : V) : Prop := G.adj w r ∧ C w = 0

/-- **A door serves at most two pairs**, so there are at least `pairs / 2` doors. -/
theorem doors_half {C : Board V} (d : Within G r) (co : Costly G r C) (sh : PileShape G r C) :
    pairSum G C ≤ 2 * sites G (Exit G r C) := by
  classical
  have ex : ∀ x, ∃ q : V × V, 2 ≤ C x → G.adj x q.1 ∧ C q.1 = 1 ∧ G.adj q.1 q.2 ∧ Exit G r C q.2 := by
    intro x
    by_cases h : 2 ≤ C x
    · obtain ⟨o,_,s⟩ := sh x h
      obtain ⟨u,a,m⟩ := outer_nbr d o
      obtain ⟨w,b,c⟩ := m.2.2
      exact ⟨(u,w),fun _ => ⟨a,(s u a m).1,b,c,(s u a m).2 w b c⟩⟩
    · exact ⟨(r,r),fun h' => absurd h' h⟩
  let q : V → V × V := fun x => Classical.choose (ex x)
  have hq : ∀ x, 2 ≤ C x → G.adj x (q x).1 ∧ C (q x).1 = 1 ∧ G.adj (q x).1 (q x).2 ∧ Exit G r C (q x).2 :=
    fun x => Classical.choose_spec (ex x)
  have load : ∀ w, total G.verts (fun x => if (q x).2 = w then C x / 2 else 0) ≤
      2 * (if Exit G r C w then 1 else 0) := by
    intro w
    let U : Board V := fun x => if (q x).2 = w then C x / 2 else 0
    have uU : ∀ x, 1 ≤ U x → (q x).2 = w ∧ 2 ≤ C x := by
      intro x h
      by_cases c : (q x).2 = w
      · simp only [U,if_pos c] at h; exact ⟨c,by omega⟩
      · simp only [U,if_neg c] at h; omega
    have uC : ∀ x, 2 * U x ≤ C x := by
      intro x
      by_cases c : (q x).2 = w
      · simp only [U,if_pos c]; omega
      · simp only [U,if_neg c]; omega
    show mass G U ≤ _
    apply Classical.byContradiction
    intro big
    have pos : 1 ≤ mass G U := by
      by_cases c : Exit G r C w
      · rw [if_pos c] at big; omega
      · rw [if_neg c] at big; omega
    obtain ⟨x0,h0⟩ : ∃ x, 1 ≤ U x := by
      apply Classical.byContradiction
      intro no
      have z : U = sg [] := by
        funext x
        have : ¬ 1 ≤ U x := fun h => no ⟨x,h⟩
        simp only [sg,List.count_nil]; omega
      rw [z,mass_sg] at pos; simp at pos
    have door : Exit G r C w := by
      obtain ⟨a,b⟩ := uU x0 h0
      have := (hq x0 b).2.2.2; rwa [a] at this
    rw [if_pos door] at big
    obtain ⟨U',le,three,min⟩ := minimal_board (G := G) (fun U => 3 ≤ mass G U) _ U rfl (by omega)
    obtain ⟨x,hx⟩ : ∃ x, 1 ≤ U' x := by
      apply Classical.byContradiction
      intro no
      have z : U' = sg [] := by
        funext x
        have : ¬ 1 ≤ U' x := fun h => no ⟨x,h⟩
        simp only [sg,List.count_nil]; omega
      rw [z,mass_sg] at three; simp at three
    have m3 : mass G U' = 3 := by
      have := min x hx; have := mass_drop (G := G) hx; omega
    have info : ∀ y, 1 ≤ U' y → 2 ≤ C y ∧ G.adj y (q y).1 ∧ C (q y).1 = 1 ∧ G.adj (q y).1 w := by
      intro y hy
      obtain ⟨a,b⟩ := uU y (Nat.le_trans hy (le y))
      obtain ⟨c1,c2,c3,_⟩ := hq y b
      exact ⟨b,c1,c2,a ▸ c3⟩
    obtain ⟨xx,xh,hh,hw⟩ := info x hx
    by_cases same : ∀ y, 1 ≤ U' y → (q y).1 = (q x).1
    · -- one hub: four pebbles there
      have g := gather_pairs (G := G) (h := (q x).1) 3 U' m3 (fun y hy => same y hy ▸ (info y hy).2.1)
      have win := near_two door.1 (move_one (k := 2) hw (delivers_plus (i := 3) (j := 1) g (lone (q x).1 1)))
      have c := co _ (fun y => by
        have a := uC y; have b := le y
        by_cases e : y = (q x).1
        · have z : U' y = 0 := by
            apply Classical.byContradiction
            intro n
            have := (info y (by omega)).1; rw [e] at this; omega
          subst e; simp only [addBoard,single,if_true]; omega
        · simp only [addBoard,single,if_neg e]; omega) win
      have dbl : mass G (fun y => 2 * U' y) = 2 * mass G U' := by
        have e : (fun y => 2 * U' y) = addBoard U' U' := by funext y; simp only [addBoard]; omega
        rw [e,mass_add]; omega
      rw [mass_add,mass_single,dbl] at c; omega
    · -- two hubs: one pebble from each
      obtain ⟨y,hy,ne⟩ : ∃ y, 1 ≤ U' y ∧ (q y).1 ≠ (q x).1 := by
        apply Classical.byContradiction
        intro no
        exact same fun y hy => Classical.byContradiction fun n => no ⟨y,hy,n⟩
      obtain ⟨yy,yh,hh',hw'⟩ := info y hy
      have one : ∀ {t : V}, G.adj t (q t).1 → G.adj (q t).1 w →
          Delivers G (addBoard (single t 2) (single (q t).1 1)) w 1 := fun a b =>
        move_one (k := 1) b (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a (lone _ 2)) (lone _ 1))
      have win := near_two door.1 (delivers_plus (i := 1) (j := 1) (one xh hw) (one yh hw'))
      have xy : x ≠ y := fun e => ne (by rw [e])
      have c := co _ (fun t => by
        by_cases e1 : t = x
        · have n1 : ¬ t = (q x).1 := fun e => by rw [← e,e1] at hh; omega
          have n2 : ¬ t = (q y).1 := fun e => by rw [← e,e1] at hh'; omega
          have n3 : ¬ t = y := fun e => xy (e1.symm.trans e)
          simp only [addBoard,single,if_neg n1,if_neg n2,if_neg n3,if_pos e1]; rw [e1]; omega
        · by_cases e2 : t = y
          · have n1 : ¬ t = (q x).1 := fun e => by rw [← e,e2] at hh; omega
            have n2 : ¬ t = (q y).1 := fun e => by rw [← e,e2] at hh'; omega
            simp only [addBoard,single,if_neg n1,if_neg n2,if_neg e1,if_pos e2]; rw [e2]; omega
          · by_cases e3 : t = (q x).1
            · have n2 : ¬ t = (q y).1 := fun e => ne (e.symm.trans e3)
              simp only [addBoard,single,if_neg n2,if_neg e1,if_neg e2,if_pos e3]; rw [e3]; omega
            · by_cases e4 : t = (q y).1
              · simp only [addBoard,single,if_neg e1,if_neg e2,if_neg e3,if_pos e4]; rw [e4]; omega
              · simp only [addBoard,single,if_neg e1,if_neg e2,if_neg e3,if_neg e4]; omega) win
      rw [mass_add,mass_add,mass_add,mass_single,mass_single,mass_single,mass_single] at c; omega
  have sum := total_sort (G := G) (fun x => C x / 2) (fun x => (q x).2) G.verts
  have two : 2 * sites G (Exit G r C) = total G.verts (fun w => 2 * (if Exit G r C w then 1 else 0)) := by
    unfold sites
    rw [show (fun w => 2 * (if Exit G r C w then 1 else 0)) =
      fun w => (if Exit G r C w then 1 else 0) + (if Exit G r C w then 1 else 0) from funext fun w => by omega,
      total_add]
    omega
  unfold pairSum
  rw [two,sum]
  exact total_le_total fun w _ => load w

variable {A B : Board V} {l : List V}

/-- **Joined full groups: eight pairs exactly.** -/
theorem joined_only_eight {C : Board V} {u u' w w' : V} (d : Within G r) (all : Priced G r C) (root : C r = 0)
    (cost : ∀ W, leBoard W C → Solves G W r → pairSum G C + 2 ≤ mass G W) (ff : FillFree G C)
    (fail : ¬ Delivers G C r 2)
    (ma : mass G A = 4) (mb : mass G B = 4) (ea : ∀ v, A v % 2 = 0) (eb : ∀ v, B v % 2 = 0)
    (da : Delivers G A u 2) (db : Delivers G B u' 2)
    (uw : G.adj u w) (wr : G.adj w r) (uw' : G.adj u' w') (wr' : G.adj w' r)
    (path : PathList G u u' l) (nd : l.Nodup) (rl : r ∉ l)
    (le : leBoard (addBoard (sg l) (addBoard A B)) C) : pairSum G C ≤ 8 := by
  classical
  by_cases eight : 8 ≤ pairSum G C
  case neg => omega
  have zero : ∀ v, C v % 2 = 0 → C v = 0 := fun v h => by have := ff.1 v; omega
  have co : Costly G r C := fun W a b => by have := cost W a b; omega
  have doors := doors_half d co (pile_shape d co ff)
  obtain ⟨K,eK,g⟩ := joined_gate all fail eight ma mb da db uw wr uw' wr' path nd rl le
  have link := linked_of_path path (port_hub db uw' wr') A (port_hub da uw wr)
  have eC : C = addBoard (addBoard K (sg l)) (addBoard A B) := by
    funext v; have := eK v; simp only [addBoard]; omega
  have j : Joined G r A B K l := by
    refine ⟨link,nd,rl,by rwa [← eC],g.lose,g.off,fun x h => ?_⟩
    by_cases xl : x ∈ l
    · exact g.off x xl
    · have := eK x; have := sg_zero xl; have := ea x; have := eb x; have := zero x
      omega
  let p : V → Bool := fun v => decide (Solves G (addBoard K (single v 1)) r)
  have cross : ∀ v, p v = true ↔ Solves G (addBoard K (single v 1)) r := fun v => by simp [p]
  have many := j.many all eK ma mb p cross
  let L := l.filter p
  have ndL : L.Nodup := nd.filter _
  have inL : ∀ v ∈ L, v ∈ l ∧ Solves G (addBoard K (single v 1)) r := fun v h =>
    ⟨(List.mem_filter.1 h).1,(cross v).1 (List.mem_filter.1 h).2⟩
  have len : 2 ≤ L.length := by show 2 ≤ (l.filter p).length; omega
  have ends : ∀ x, ∃ z : V, x ∈ L → ¬ G.adj z r ∧ OwnEnd G r K l x z := by
    intro x
    by_cases h : x ∈ L
    · obtain ⟨v,hv,vx⟩ := two_other ndL len x h
      obtain ⟨z,e,a,b,_⟩ := j.ends_exist (inL v hv).1 (inL x h).1 vx (inL v hv).2 (inL x h).2
      exact ⟨z,fun _ => ⟨a.2,b⟩⟩
    · exact ⟨r,fun h' => absurd h' h⟩
  let f : V → V := fun x => Classical.choose (ends x)
  have hf : ∀ x, x ∈ L → ¬ G.adj (f x) r ∧ OwnEnd G r K l x (f x) := fun x => Classical.choose_spec (ends x)
  have key : ∀ M : List V, M.Nodup → (∀ x ∈ M, x ∈ L) →
      ∃ N : List V, N.Nodup ∧ N.length = M.length ∧ ∀ s ∈ N, ∃ x ∈ M, ¬ G.adj s r ∧ OwnEnd G r K l x s := by
    intro M
    induction M with
    | nil => intro _ _; exact ⟨[],by simp,by simp,by simp⟩
    | cons a M ih =>
      intro nm sub
      obtain ⟨N,n1,n2,n3⟩ := ih (List.nodup_cons.1 nm).2 (fun x h => sub x (List.mem_cons_of_mem _ h))
      obtain ⟨o0,o1⟩ := hf a (sub a (by simp))
      refine ⟨f a :: N,List.nodup_cons.2 ⟨fun h => ?_,n1⟩,by simp [n2],fun s h => ?_⟩
      · obtain ⟨x,xm,_,o'⟩ := n3 _ h
        have xa : a ≠ x := fun e => (List.nodup_cons.1 nm).1 (e ▸ xm)
        exact j.ends_apart (inL a (sub a (by simp))).1 (inL x (sub x (List.mem_cons_of_mem _ xm))).1 xa o1 o'
      · rcases List.mem_cons.1 h with h | h
        · exact ⟨a,by simp,h ▸ o0,h ▸ o1⟩
        · obtain ⟨x,xm,o⟩ := n3 s h
          exact ⟨x,List.mem_cons_of_mem _ xm,o⟩
  obtain ⟨N,n1,n2,n3⟩ := key L ndL (fun _ h => h)
  have bound := length_le_sites (G := G) (Z := fun v => (C v = 0 ∧ v ≠ r) ∧ ¬ G.adj v r) n1 (fun s h => by
    obtain ⟨x,_,na,k0,sl,sr,_⟩ := n3 s h
    have := eK s; have := sg_zero sl; have := ea s; have := eb s; have := zero s
    exact ⟨⟨by omega,sr⟩,na⟩)
  have split : sites G (Exit G r C) + sites G (fun v => (C v = 0 ∧ v ≠ r) ∧ ¬ G.adj v r) =
      sites G (fun v => C v = 0 ∧ v ≠ r) := by
    unfold sites
    rw [← total_add]
    refine total_congr fun v _ => ?_
    by_cases a : G.adj v r
    · have : v ≠ r := fun e => G.irrefl _ (e ▸ a)
      simp [Exit,a,this]
    · simp [Exit,a]
  have few := few_empty all root zero
  have : (l.filter p).length = L.length := rfl
  omega
end Seven
#print axioms Seven.doors_half
#print axioms Seven.joined_only_eight
