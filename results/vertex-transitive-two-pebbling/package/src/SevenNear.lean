import SevenFull

/-! Doubly empty sites. Only those next to the root, through sites empty in the root layer and
    occupied in the donor, can stop the lift. The donor alone supplies every other unit. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- A site whose arcs leave one donor pebble unused. -/
def Good (G : Graph V) (m : Arcs V) (B : Board V) (y : V) : Prop :=
  2 * outOf G m y + 1 ≤ B y + into G m y

/-- A chain of arcs to the root through good sites. -/
def Lane (G : Graph V) (r : V) (m : Arcs V) (B : Board V) : Nat → V → Prop
  | 0, x => 0 < m x r
  | n+1, x => ∃ y, 0 < m x y ∧ Good G m B y ∧ Lane G r m B n y

theorem Lane.sends {m : Arcs V} {B : Board V} : ∀ {n : Nat} {x : V}, Lane G r m B n x →
    0 < outOf G m x
  | 0, _, h => Nat.lt_of_lt_of_le h (le_out m _ _)
  | _+1, _, ⟨_,h,_⟩ => Nat.lt_of_lt_of_le h (le_out m _ _)

theorem Lane.keep {m m' : Arcs V} {B B' : Board V} {v : V} {N : Nat} (src : into G m v = 0)
    (same : ∀ a b, a ≠ v → m' a b = m a b)
    (good : ∀ n y, n < N → Lane G r m B n y → y ≠ v → Good G m B y → Good G m' B' y) :
    ∀ n z, n ≤ N → z ≠ v → Lane G r m B n z → Lane G r m' B' n z := by
  intro n
  induction n with
  | zero => intro z _ zv h; show 0 < m' z r; rw [same _ _ zv]; exact h
  | succ n ih =>
    intro z hn zv ⟨y,h,g,l⟩
    have yv : y ≠ v := by
      intro q; subst q; have := le_into (G:=G) m z y; omega
    exact ⟨y,by rw [same _ _ zv]; exact h,good n y (by omega) l yv g,ih y (by omega) yv l⟩

/-- Firing a flow of the donor alone, with one unit sent through the root layer at the end. -/
theorem run_donor : ∀ (k : Nat) (A B : Board V) (m : Arcs V), size G m = k →
    (∀ a b, 0 < m a b → G.adj a b) → (∀ b, m r b = 0) → Sourced G m →
    (∀ v, 0 < outOf G m v → 2 * outOf G m v ≤ B v + into G m v) →
    ((1 ≤ B r ∧ 0 < into G m r) ∨ ∃ n x, Lane G r m B n x ∧
      (1 ≤ A x ∨ 2 * outOf G m x + 2 ≤ B x + into G m x)) →
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  intro k
  induction k with
  | zero =>
    intro A B m e _ _ _ _ crit
    have none : ∀ a, outOf G m a = 0 := fun a => (total_eq_zero_iff.mp e) a (G.complete a)
    rcases crit with ⟨_,h⟩ | ⟨n,x,l,_⟩
    · obtain ⟨a,ha⟩ := of_into h
      have := none a; have := le_out (G:=G) m a r; omega
    · have := none x; have := l.sends; omega
  | succ k ih =>
    intro A B m e edge stop src cap crit
    have some : ∃ a b, 0 < m a b := by
      rcases crit with ⟨_,h⟩ | ⟨n,x,l,_⟩
      · obtain ⟨a,ha⟩ := of_into h; exact ⟨a,r,ha⟩
      · obtain ⟨b,hb⟩ := of_out l.sends; exact ⟨x,b,hb⟩
    obtain ⟨v,w0,pos0,root⟩ := src m (fun _ _ => Nat.le_refl _) some
    have vr : v ≠ r := fun q => by subst q; have := stop w0; omega
    have facts : ∀ w, 0 < m v w → G.adj v w ∧ w ≠ v ∧
        (∀ x, outOf G m x = outOf G (take m v w) x + if x = v then 1 else 0) ∧
        (∀ x, into G m x = into G (take m v w) x + if x = w then 1 else 0) ∧
        size G (take m v w) = k ∧ (∀ a b, 0 < take m v w a b → G.adj a b) ∧
        (∀ b, take m v w r b = 0) ∧ Sourced G (take m v w) := by
      intro w pos
      have eq := put_take pos
      have le : ∀ a b, take m v w a b ≤ m a b := fun a b => Nat.sub_le _ _
      refine ⟨edge v w pos,fun q => ?_,fun x => ?_,fun x => ?_,?_,?_,?_,?_⟩
      · subst q; exact G.irrefl _ (edge _ _ pos)
      · have := out_put (G:=G) (take m v w) v w x; rwa [eq] at this
      · have := into_put (G:=G) (take m v w) v w x; rwa [eq] at this
      · have := size_put (G:=G) (take m v w) v w; rw [eq,e] at this; omega
      · exact fun a b h => edge a b (Nat.lt_of_lt_of_le h (le a b))
      · intro b; have := stop b; have := le r b; omega
      · exact fun m' h => src m' (fun a b => Nat.le_trans (h a b) (le a b))
    have capv := cap v (Nat.lt_of_lt_of_le pos0 (le_out m v w0))
    rw [root] at capv
    by_cases here : ∃ y, 0 < m v y ∧ (y = r ∨ (Good G m B y ∧ ∃ n, Lane G r m B n y)) ∧
        (1 ≤ A v ∨ 2 * outOf G m v + 2 ≤ B v + into G m v)
    · obtain ⟨y,pos,next,ready⟩ := here
      rw [root] at ready
      obtain ⟨a,yv,o,i,sz,ed,st,so⟩ := facts y pos
      have ov := o v; rw [if_pos rfl] at ov
      have finish : ∀ A1 B1 : Board V, 1 ≤ A1 y → (∀ x, x ≠ v → B1 x = B x) →
          2 * outOf G m v ≤ B1 v + 2 → Solves (Cart G K2Graph) (two A1 B1) (r,0) := by
        intro A1 B1 one sb cv
        rcases next with q | ⟨gy,n,ln⟩
        · subst q; exact done0 one
        have least : ∃ n, Lane G r m B n y ∧ ∀ j, j < n → ¬ Lane G r m B j y := by
          induction n using Nat.strongRecOn with
          | ind n ihn =>
            by_cases h : ∃ j, j < n ∧ Lane G r m B j y
            · obtain ⟨j,jn,hj⟩ := h; exact ihn j jn hj
            · exact ⟨n,ln,fun j jn hj => h ⟨j,jn,hj⟩⟩
        obtain ⟨n,ln,low⟩ := least
        refine ih A1 B1 (take m v y) sz ed st so ?_ (Or.inr ⟨n,y,?_,Or.inl one⟩)
        · intro x hx
          have ox := o x; have ix := i x
          by_cases xv : x = v
          · subst xv; rw [if_pos rfl] at ox; omega
          rw [if_neg xv] at ox
          have c := cap x (by omega)
          rw [sb x xv]
          by_cases xy : x = y
          · subst xy; rw [if_pos rfl] at ix; unfold Good at gy; omega
          · rw [if_neg xy] at ix; omega
        · refine Lane.keep root (fun a b q => by simp [take,q]) ?_ n y (Nat.le_refl _) yv ln
          intro j z jn lz zv gz
          have zy : z ≠ y := fun q => low j jn (q ▸ lz)
          have oz := o z; have iz := i z
          rw [if_neg zv] at oz; rw [if_neg zy] at iz
          unfold Good at gz ⊢; rw [sb z zv]; omega
      by_cases a2 : 2 ≤ A v
      · exact hop0 a a2 (finish _ _ (by simp [hop,yv]) (fun _ _ => rfl) (by omega))
      by_cases a1 : A v = 1
      · refine lift1 (v:=v) (by omega) (hop0 a (by simp [addBoard,single]; omega)
          (finish _ _ (by simp [hop,yv]) ?_ ?_))
        · intro x xv; simp [less,xv]
        · simp only [less,if_true]; omega
      · refine lift1 (v:=v) (by omega) (lift1 (v:=v) (by simp [less]; omega)
          (hop0 a (by simp [addBoard,single]) (finish _ _ (by simp [hop,yv]) ?_ ?_)))
        · intro x xv; simp [less,xv]
        · simp only [less,if_true]; omega
    obtain ⟨a,wv,o,i,sz,ed,st,so⟩ := facts w0 pos0
    have ov := o v; rw [if_pos rfl] at ov
    have b2 : 2 ≤ B v := by omega
    have move : ∀ x, x ≠ v → hop B v w0 x = B x + if x = w0 then 1 else 0 := by
      intro x xv; simp only [hop,if_neg xv]; split <;> omega
    have at_v : hop B v w0 v = B v - 2 := by simp [hop]
    by_cases fin : w0 = r ∧ 1 ≤ B r
    · refine hop1 a b2 (done1 ?_)
      rw [move r (Ne.symm vr),if_pos fin.1.symm]; omega
    refine hop1 a b2 (ih A (hop B v w0) (take m v w0) sz ed st so ?_ ?_)
    · intro x hx
      have ox := o x; have ix := i x
      by_cases xv : x = v
      · subst xv; rw [if_pos rfl] at ox; omega
      rw [if_neg xv] at ox
      have c := cap x (by omega)
      rw [move x xv]; omega
    · rcases crit with ⟨h1,h2⟩ | ⟨n,x,l,h⟩
      · left
        have ir := i r
        have ne : ¬ r = w0 := fun q => fin ⟨q.symm,h1⟩
        rw [if_neg ne] at ir
        rw [move r (Ne.symm vr),if_neg ne]; omega
      · right
        have xv : x ≠ v := by
          intro q; subst q
          cases n with
          | zero => exact here ⟨r,l,Or.inl rfl,h⟩
          | succ n => obtain ⟨y,p,g,l⟩ := l; exact here ⟨y,p,Or.inr ⟨g,n,l⟩,h⟩
        refine ⟨n,x,Lane.keep root (fun a b q => by simp [take,q]) ?_ n x (Nat.le_refl _) xv l,?_⟩
        · intro j z _ _ zv gz
          have oz := o z; have iz := i z
          rw [if_neg zv] at oz
          unfold Good at gz ⊢; rw [move z zv]; omega
        · have ox := o x; have ix := i x
          rw [if_neg xv] at ox
          rw [move x xv]; omega
end Seven
