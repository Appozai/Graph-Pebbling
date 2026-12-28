import ParityPlan
import BlockSend
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Parity
set_option maxHeartbeats 1100000
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

theorem flip (f : Y → Option X) (xs : List X) (ys : List Y) (w : X → Nat)
    (colors : ∀ y ∈ ys, f y ∈ none :: xs.map some)
    (nd : xs.Nodup) (big : 2*xs.length+1 ≤ ys.length) :
    ∃ es : List (Y × Option X), es.length ≤ xs.length ∧
      (∀ y, (es.map Prod.fst).count y ≤ ys.count y) ∧
      (∀ a ∈ es, f a.1 ≠ a.2) ∧
      (es.map Prod.snd).Nodup ∧
      (∀ x ∈ es.map Prod.snd, x ∈ none :: xs.map some) ∧
      (∀ i ∈ xs, (w i + (es.map (fun e => f e.1)).count (some i) +
        (es.map Prod.snd).count (some i))%2 = 1) := by
  let U := none :: xs.map some
  let bad := xs.filter (fun i => decide (w i%2=0))
  let slots : List (Option X) := if bad.length%2=0 then bad.map some else none::bad.map some
  have bn : bad.Nodup := nd.filter _
  have un : (bad.map some).Nodup := map_nd bn (by simp)
  have sn : slots.Nodup := by unfold slots; split <;> simp [un]
  have be : bad.length ≤ xs.length := List.length_filter_le _ _
  have ul : U.length = xs.length+1 := by simp [U]
  have len : slots.length ≤ U.length ∧ slots.length%2=0 := by
    unfold slots; split <;> simp only [List.length_map,List.length_cons] <;> omega
  have mem (i : X) : some i ∈ slots ↔ i ∈ xs ∧ w i%2=0 := by
    unfold slots; split <;> simp [bad]
  have sub : slots ⊆ U := by
    rintro (_|i) h
    · exact .head _
    exact .tail _ (List.mem_map.mpr ⟨i,((mem i).mp h).1,rfl⟩)
  obtain ⟨es,⟨stock,sep,unique,sites,par⟩,cost,save⟩ :=
    plan f U slots ys colors sub sn len.2 (by omega)
  refine ⟨es,by by_cases a : slots.length=U.length
                · have := save a (by omega); omega
                omega,stock,sep,unique,fun x hx => sub (sites x hx),?_⟩
  intro i hi
  have p := par (some i)
  by_cases z : w i%2=0
  · have t := List.count_pos_iff.mpr ((mem i).mpr ⟨hi,z⟩)
    have k := distinct_counts slots sn (some i)
    simp only [List.count_eq_countP,Blocks.compare] at p k t ⊢
    omega
  have eq := List.count_eq_zero.mpr (show some i ∉ slots from fun r => z ((mem i).mp r).2)
  simp only [List.count_eq_countP,Blocks.compare] at p eq ⊢
  omega

variable {D m l : Nat} {s : Fin (D-3) → Nat}
def tag (xs : List (Fin m)) (x : V s m l) : Option (Fin m) :=
  match x with
  | .bot3 i _ => if i ∈ xs then some i else none
  | .bot1 j => if h : j.val < m then
      if (⟨j.val,h⟩ : Fin m) ∈ xs then some ⟨j.val,h⟩ else none
    else none
  | _ => none

theorem valid_tag (xs : List (Fin m)) (x : V s m l) : tag xs x ∈ none :: xs.map some := by
  cases x <;> simp only [tag] <;> (try split) <;> (try split) <;> simp_all

abbrev port (i : Fin m) : V s m l := .bot3 i 0
def enter (outside : V s m l) : Option (Fin m) → V s m l
  | none => outside
  | some i => port i

theorem enter_tag {xs : List (Fin m)} {out : V s m l} (hout : tag xs out = none)
    {c} (h : c ∈ none::xs.map some) : tag xs (enter out c) = c := by
  cases c with
  | none => exact hout
  | some i =>
    have hi : i ∈ xs := by simpa using h
    simp [enter,port,tag,hi]

theorem adjacent (B : Board (V s m l)) (xs : List (Fin m)) (out : V s m l)
    (shape : out = .vx ∨ ∃ j, j ∉ xs ∧ out=port j)
    {x : V s m l} (hx : x ∈ pool B) {c} (hc : c ∈ none :: xs.map some)
    (ne : tag xs x ≠ c) : (G s m l).adj x (enter out c) := by
  cases c with
  | some i =>
    have hi : i ∈ xs := by simpa using hc
    apply external B hx
    intro e
    cases x <;> simp [color] at e
    subst i; simp [tag,hi] at ne
  | none =>
    change (G s m l).adj x out
    rcases shape with rfl|⟨j,nj,rfl⟩
    · cases x <;> simp [tag,G,LambdaTTF,lambdaAdjBool] at ne ⊢
    apply external B hx
    intro e
    cases x <;> simp [color] at e
    subst j; simp [tag,nj] at ne
end Parity
