import FarSix
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Far
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V} {c : Connected G}
  {x y z g u : V}

omit [DecidableEq V] in
theorem cross (c : Connected G) (T : V → Prop) (i : T x) (j : ¬ T r) :
    ∃ y z, T y ∧ ¬ T z ∧ G.adj y z := by
  obtain ⟨_,a⟩ := c x r
  induction a with
  | refl => exact False.elim (j i)
  | @step v w _ _ e _ ih =>
    by_cases p : T w
    · exact ih p j
    exact ⟨_,_,i,p,e⟩

omit [DecidableEq V] in
theorem boundary (c : Connected G) (a : Away G r x) : ∃ v, Away G r v ∧ Exit G r v := by
  obtain ⟨y,z,b,j,e⟩ := cross (r:=r) c (Away G r) a (fun t => t.1 rfl)
  exact ⟨y,b,Classical.byContradiction (fun n => j (next_far b e n))⟩

theorem cap_pair (d : Minimal G c r B) (h : (far G r).length ≤ 4)
    (a : Away G r x) (b : Away G r y) (n : x≠y) (k : Nat) (mx : ∀ v, B v/2 ≤ k) :
    P G B ≤ B x/2 + B y/2 + 2*k := by
  have m := (mem _).2 a
  have l := (List.Nodup.mem_erase_iff (nodup G r)).mpr ⟨Ne.symm n,(mem _).2 b⟩
  let R := ((far G r).erase x).erase y
  have z : R.length ≤ 2 := by
    unfold R; rw [List.length_erase_of_mem l,List.length_erase_of_mem m]; omega
  have t : total R (pairs B) ≤ 2*k := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right k z); rw [← total_const]
    exact total_le_total (fun v _ => mx v)
  rw [pairs_far d,remove (nodup _ _) m,remove ((nodup G r).erase x) l]
  change B x/2+(B y/2+total R (pairs B)) ≤ _; omega

theorem peak (d : Minimal G c r B) :
    ∃ x, 2 ≤ B x ∧ ∀ v, B v/2 ≤ B x/2 := by
  let p := P G B
  have ge (v : V) : B v/2 ≤ p := le_total_of_mem (f:=pairs B) (G.complete v)
  obtain ⟨y,i⟩ := hot d
  obtain ⟨_,⟨x,rfl⟩,h⟩ := nat_least (fun k => ∃ v, p-B v/2=k) ⟨_,y,rfl⟩
  have m (v : V) : B v/2 ≤ B x/2 := by
    have k : ¬ p-B v/2 < p-B x/2 := fun j => h _ j ⟨v,rfl⟩
    have := ge v; omega
  exact ⟨x,by have := m y; omega,m⟩

theorem large_peak (d : Minimal G c r B) (h : (far G r).length ≤ 4)
    (p : 2 ≤ B x) (mx : ∀ v, B v/2 ≤ B x/2) : 6 ≤ B x := by
  by_cases l : 6 ≤ B x
  · exact l
  have m := p5 d h
  have s : 6 ≤ P G B := by have hh : P G B ≠ 5 := not_five d h; omega
  have ax := deep d p
  obtain ⟨z,az,ez⟩ := boundary c ax.1
  have gz : B z ≤ 1 := Nat.le_of_not_gt (fun b => (deep d b).2 ez)
  have max (v : V) : B v/2 ≤ 2 := by have := mx v; omega
  have val (v : V) (av : Away G r v) (n : v≠z) : B v/2=2 := by
    have := cap_pair d h av az n 2 max; have := max v; omega
  have e (v : V) (av : Away G r v) (n : v≠z) : ¬Exit G r v :=
    (deep d (x:=v) (by have := val _ av n; omega)).2
  have xz : x≠z := fun t => ax.2 (t ▸ ez)
  have q := cap_pair d h ax.1 az xz 2 max
  have t := val _ ax.1 xz
  have sc := Scap G r B
  have ee (v : V) (av : Away G r v) (n : v≠z) : G.adj v z := by
    have vv : 2 ≤ B v := by have := val _ av n; omega
    by_cases i : G.adj v z
    · exact i
    have no (j : V) (vj : G.adj v j) : ¬Exit G r j :=
      e j (next_far av vj (e v av n)) (fun b => i (b ▸ vj))
    have sl (a b : V) (va : G.adj v a) (ab : G.adj a b) : ¬ Fast G r B b := by
      have af := next_far av va (e v av n)
      exact cap2 d (x:=a) (by have := val _ af (fun i' => i (i' ▸ va)); omega) ab
    have := slow_score d vv no sl; omega
  obtain ⟨y,ay,yx,yz⟩ : ∃ y, Away G r y ∧ y≠x ∧ y≠z := by
    apply Classical.byContradiction; intro no
    have k := except_total (nodup G r) ((mem _).2 ax.1) (pairs B) 0 (by
      intro i b n
      have j : i=z := Classical.byContradiction (fun u => no ⟨i,(mem _).1 b,n,u⟩)
      subst i; unfold pairs; omega)
    rw [← pairs_far d] at k; unfold pairs at k; omega
  have v := val _ ay yz
  have ex := ee _ ax.1 xz
  have ey := ee _ ay yz
  have b := filled d p ex
  obtain ⟨g,f,j⟩ := ez
  have w := send (via (meet (parcel ex 2) (parcel ey 1)) f 1 2 (by decide)) j (k:=1) (by decide)
  have sub : leBoard (addBoard (addBoard (single x 4) (single y 2)) (single z 1)) B := by
    intro i; by_cases a : i=x
    · subst i; simp [addBoard,single,Ne.symm yx,xz]; omega
    by_cases u : i=y
    · subst i; simp [addBoard,single,a,yz]; omega
    by_cases r : i=z
    · subst i; simp [addBoard,single,a,u,b]
    simp [addBoard,single,a,u,r]
  have b' := cheap d sub w; simp only [mass_add,mass_single] at b'; omega

theorem no_short (d : Minimal G c r B) (h : (far G r).length ≤ 4)
    (p : 6 ≤ B x) (mx : ∀ v, B v/2 ≤ B x/2)
    (e : G.adj x y) (f : G.adj y z) : ¬ Exit G r z := by
  intro ex
  have t := huge d h p; have u := Scap G r B
  have a : 2 ≤ B x := by omega
  have ax := deep d a
  have ay := next_far ax.1 e ax.2
  have az := next_far ay f (no_exit d h p _ e)
  have xz : x≠z := fun t => ax.2 (t ▸ ex)
  have cut := cap_pair d h ay az (ne f) _ mx
  have g : B z ≤ 1 := Nat.le_of_not_gt (fun b => (deep d b).2 ex)
  have y1 := filled d a e
  have y5 : B y ≤ 5 := Nat.le_of_not_gt (fun b => no_exit d h b _ f ex)
  obtain ⟨v,j,l⟩ := ex
  by_cases k : B z=0
  · have bz := empty_bound az B k
    have y0 : B y ≤ 1 := Nat.le_of_not_gt (fun a => by have := filled d a f; omega)
    have w := send (send (via (parcel e 7) f 1 4 (by decide)) j (k:=2) (by decide)) l (k:=1) (by decide)
    have sub : leBoard (addBoard (single x 14) (single y 1)) B := by
      intro i; by_cases b : i=x
      · subst i; simp [addBoard,single,ne e]; omega
      by_cases m : i=y
      · subst i; simp [addBoard,single,b,y1]
      simp [addBoard,single,b,m]
    have := cheap d sub w; simp only [mass_add,mass_single] at this; omega
  have w := send (via (via (parcel e 5) f 1 3 (by decide)) j 1 2 (by decide)) l (k:=1) (by decide)
  have sub : leBoard (addBoard (addBoard (single x 10) (single y 1)) (single z 1)) B := by
    intro i; by_cases b : i=x
    · subst i; simp [addBoard,single,ne e,xz]; omega
    by_cases m : i=y
    · subst i; simp [addBoard,single,b,ne f,y1]
    by_cases t : i=z
    · subst i; simp [addBoard,single,b,m]; omega
    simp [addBoard,single,b,m,t]
  have := cheap d sub w; simp only [mass_add,mass_single] at this; omega

#print axioms no_short
end Prepub.Far
