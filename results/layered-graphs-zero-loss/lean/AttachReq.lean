import BlockPZL
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Attach
set_option maxHeartbeats 1200000
variable {D l : Nat} {s : Fin (D-3) → Nat}

def req (q : Nat) (B : Board (X s l)) (i : Nat) (h : i ≤ D-3) :=
  if q=1 then upperReq B i h else reqTwo B i h

theorem next (q : Nat) (B : Board (X s l)) (i : Nat) (h : i+1 ≤ D-3) :
    req q B (i+1) h = max (req q B i (by omega) - upPairs B ⟨i,h⟩)
        (2*req q B i (by omega) - upMass B ⟨i,h⟩) := by
  unfold req; split <;> rfl

def put (B : Board (X s l)) (x : X s l) := addBoard B (single x 1)

def near (x : X s l) := x = .v0 ∨ ∃ j a, j.val = 0 ∧ x = .up j a

theorem deeper {x : X s l} (hx : near x) (B : Board (X s l))
    (j : Fin (D-3)) (hj : 1 ≤ j.val) :
    upPairs (put B x) j = upPairs B j ∧ upMass (put B x) j = upMass B j := by
  have z (a : Fin (s j)) : put B x (.up j a) = B (.up j a) := by
    have ne : (LambdaVert.up j a : X s l) ≠ x := by
      rcases hx with rfl | ⟨k,b,e,rfl⟩
      · simp
      intro h; have := (LambdaVert.up.inj h).1; subst k; omega
    simp [put,addBoard,single,ne]
  simp only [upPairs,upMass,z,and_self]

theorem lower {x : X s l} (hx : near x) (B : Board (X s l)) :
    botPool (put B x) = botPool B ∧ midPairs (put B x) = midPairs B ∧
    fee (put B x) = fee B := by
  have m (i) : put B x (.mid i) = B (.mid i) := by
    rcases hx with rfl | ⟨_,_,_,rfl⟩ <;> simp [put,addBoard,single]
  have b (i) (y : X s l) (hy : y ∈ groupVerts i) : put B x y = B y := by
    unfold groupVerts at hy
    split at hy
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      rcases hx with rfl | ⟨_,_,_,rfl⟩ <;> simp [put,addBoard,single]
    · obtain rfl := List.mem_singleton.mp hy
      rcases hx with rfl | ⟨_,_,_,rfl⟩ <;> simp [put,addBoard,single]
  have p : grpPairs (put B x) = grpPairs B := by
    funext i; apply total_congr; intro y hy; rw [b i y hy]
  have o : grpOdds (put B x) = grpOdds B := by
    funext i; apply total_congr; intro y hy; rw [b i y hy]
  have a : put B x .vx = B .vx := by
    rcases hx with rfl | ⟨_,_,_,rfl⟩ <;> simp [put,addBoard,single]
  refine ⟨by simp [botPool,a,p],by simp [midPairs,m],?_⟩
  funext i k; simp [fee,bit,m,topHalf,p,o]

theorem into (B : Board (X s l)) (j : Fin (D-3)) (a : Fin (s j)) :
    upMass (put B (.up j a)) j = upMass B j + 1 ∧
    upPairs (put B (.up j a)) j = upPairs B j + B (.up j a)%2 := by
  have e (i : Fin (s j)) :
      put B (.up j a) (.up j i) = B (.up j i) + (if i=a then 1 else 0) := by
    by_cases h : i=a
    · subst i; simp [put,addBoard,single]
    have ne : (LambdaVert.up j i : X s l) ≠ .up j a := by
      intro g; exact h (eq_of_heq (LambdaVert.up.inj g).2)
    simp [put,addBoard,single,h,ne]
  have g (i : Fin (s j)) :
      put B (.up j a) (.up j i)/2 = B (.up j i)/2 + (if i=a then B (.up j a)%2 else 0) := by
    rw [e]; split
    · rename_i h; subst i; omega
    omega
  have z := total_ite_eq (List.nodup_finRange _) (List.mem_finRange a)
  constructor
  · unfold upMass; simp only [e]; rw [total_add,z]
  unfold upPairs; simp only [g]; rw [total_add,z]

theorem first (B : Board (X s l)) (j : Fin (D-3)) (w : 2 ≤ s j) :
    ∃ a : Fin (s j), ∀ n : Nat,
    max (n-upPairs (put B (.up j a)) j) (2*n-upMass (put B (.up j a)) j) ≤
      max (n-upPairs B j) (2*n-upMass B j) - 1 := by
  by_cases p : ∃ a, B (.up j a)%2 = 1
  · obtain ⟨a,h⟩ := p
    refine ⟨a,fun n => ?_⟩
    rw [(into B j a).1,(into B j a).2,h]; omega
  have u : upOdds B j = 0 := by
    apply total_zero_of_all_zero; intro a _
    have bad : B (.up j a)%2 ≠ 1 := fun e => p ⟨a,e⟩
    change B (.up j a)%2 = 0; omega
  have := upMass_eq B j
  let a : Fin (s j) := ⟨0,by omega⟩
  refine ⟨a,fun n => ?_⟩
  rw [(into B j a).1,(into B j a).2]; omega

theorem drop_req (hD : 4 ≤ D) (q : Nat) (B : Board (X s l)) {x : X s l} (hx : near x)
    (e : req q (put B x) 1 (by omega) ≤ req q B 1 (by omega) - 1) :
    ∀ i (h : i ≤ D-3), 1 ≤ i → req q (put B x) i h ≤ req q B i h - 1 := by
  intro i
  induction i with
  | zero => omega
  | succ i ih =>
    intro h _
    by_cases z : i=0
    · subst i; exact e
    have := ih (by omega) (by omega)
    obtain ⟨a,b⟩ := deeper hx B ⟨i,h⟩ (Nat.pos_of_ne_zero z)
    rw [next,next q B,a,b]; omega

abbrev top (q : Nat) (B : Board (X s l)) := req q B (D-3) (Nat.le_refl _)

theorem choose (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (q : Nat)
    (B : Board (X s l)) (P : X s l → Prop)
    (access : P .v0 ∨ (∀ j a, j.val = 0 → P (.up j a))) :
    ∃ x, P x ∧ near x ∧ (q ≤ put B x .v0 ∨ top q (put B x) ≤ top q B - 1) := by
  rcases access with root | all
  · refine ⟨.v0,root,.inl rfl,?_⟩
    by_cases a : q=1
    · left; simp [put,addBoard,single,a]
    right
    apply drop_req hD q B (.inl rfl) _ _ _ (by omega)
    rw [next,next q B]
    have m (j) : upMass (put B .v0) j = upMass B j := by simp [upMass,put,addBoard,single]
    have p (j) : upPairs (put B .v0) j = upPairs B j := by simp [upPairs,put,addBoard,single]
    simp only [m,p,req,a,↓reduceIte,reqTwo]
    simp [put,addBoard,single]; omega
  let j : Fin (D-3) := ⟨0,by omega⟩
  obtain ⟨a,g⟩ := first B j (hs j)
  have n : near (s:=s) (l:=l) (.up j a) := .inr ⟨j,a,rfl,rfl⟩
  refine ⟨_,all j a rfl,n,.inr ?_⟩
  apply drop_req hD q B n _ _ _ (by omega)
  have e : req q (put B (.up j a)) 0 (by omega) = req q B 0 (by omega) := by
    unfold req; split
    · rfl
    simp [reqTwo,put,addBoard,single]
  rw [next,next q B,e]
  exact g _
end Attach
