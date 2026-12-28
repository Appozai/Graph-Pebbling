import CliqueLift
import TenSaving
open GraphPebbling.Core LayerMoves CliqueLift
open BipartiteSquare (JGraph JVert FParam DParam hParam mParam p0 pD allWordVerts
  hParam_ge DParam_ge JUp allSpineVerts finList)

namespace Tower
set_option maxHeartbeats 1500000
variable {L : Nat}

theorem small (hL : 4 ≤ L) : 10 * (allWordVerts L).length < 2^hParam L := by
  have h : 10 * DParam L * (mParam L)^(mParam L+1) < 2^hParam L :=
    BipartiteSquare.size_bound_ten_of_m (BipartiteSquare.mParam_ge_eight hL)
  rw [Nat.mul_assoc] at h
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 10 (BipartiteSquare.allWordVerts_length_le hL)) h

def weight (x : JVert L) := if x.rank = 7 then 4 else 1
def T (L : Nat) := total (allWordVerts L) weight
def w (L : Nat) := (FParam L - 2 - T L) / (DParam L-1)
def extra (L : Nat) := (FParam L - 2 - T L) % (DParam L-1)

theorem arithmetic {D t : Nat} (hd : 32 ≤ D) (ht : 16*t ≤ 2^D) :
    let a := (2^D-2-t)/(D-1)
    let b := (2^D-2-t)%(D-1)
    16 ≤ a ∧ Wide D a 0 ∧ 2+(D-1)*a+b+t = 2^D := by
  intro a b
  have hlarge : 128*D ≤ 2^D := by
    clear ht a b
    induction hd with
    | refl => decide
    | @step n h ih => have hn : 32 ≤ n := h; rw [Nat.pow_succ]; omega
  have hb : b < D-1 := Nat.mod_lt _ (by omega)
  have he : b+(D-1)*a=2^D-2-t := Nat.mod_add_div _ _
  have hf : 2^(D-1)*2=2^D := by rw [← Nat.pow_succ,show (D-1).succ=D by omega]
  have h1 : 16 ≤ a := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.mul_le_mul_left (D-1) (show a ≤ 15 by omega)
    omega
  refine ⟨h1,⟨by omega,by omega,?_⟩,by omega⟩
  rw [Nat.sub_zero]
  have h2 := Nat.mul_le_mul_right a (show 16 ≤ D-5 by omega)
  have eq : (D-1)*a = (D-5)*a + 4*a := by
    rw [← Nat.add_mul,show D-5+4=D-1 by omega]
  omega

theorem fits (hL : 4 ≤ L) : 16 ≤ w L ∧ Wide (DParam L) (w L) 0 ∧
    2+(DParam L-1)*w L+extra L+T L = FParam L := by
  have hd := DParam_ge hL
  have hh := hParam_ge hL
  have ht : T L ≤ (allWordVerts L).length*4 := by
    rw [← total_const]
    exact total_le_total (fun x _ => by unfold weight; split <;> omega)
  have hw := small hL
  have hp : 2^(hParam L+4) ≤ 2^DParam L := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add] at hp
  exact arithmetic (by omega) (by omega)

def copies : JVert L → Nat
  | .spine i _ => if i = 0 ∨ i = DParam L then 1 else w L + if i = 1 then extra L else 0
  | v@(.word ..) => weight v

theorem pos (hL : 4 ≤ L) (v : JVert L) : 0 < copies v := by
  have := (fits hL).1
  cases v with
  | spine => simp only [copies]; split <;> omega
  | word => simp only [copies,weight]; split <;> omega

abbrev X (L : Nat) := Copy (@copies L)
abbrev J (hL : 4 ≤ L) := WordBridge.graph (JGraph L hL)
abbrev H (hL : 4 ≤ L) := CliqueLift.graph copies (J hL)
def sp (L i : Nat) := JVert.spine (L:=L) (min i (DParam L)) (by omega)
theorem sp_eq {i : Nat} (hi : i ≤ DParam L) : sp L i = .spine i hi := by
  unfold sp; exact BipartiteSquare.JVert.spine_eq_cast (Nat.min_eq_left hi)

def path (hL : 4 ≤ L) : Chain (H hL) (DParam L) (w L) where
  l i := fibre copies (sp L i)
  o := first copies (pos hL) (p0 L)
  z := first copies (pos hL) (pD L)
  start := by
    rw [sp_eq (Nat.zero_le _)]
    apply singleton copies (first copies (pos hL) (p0 L)) rfl
    simp [first,copies,p0]
  finish := by
    rw [sp_eq (Nat.le_refl _)]
    apply singleton copies (first copies (pos hL) (pD L)) rfl
    simp [first,copies,pD]
  wide := (fits hL).2.1
  size := (fits hL).1
  widths i hi hd := by
    rw [length,sp_eq (Nat.le_of_lt hd)]
    simp [copies,show i ≠ 0 by omega,show i ≠ DParam L by omega]
  edges i hi x hx y hy := by
    apply Or.inl
    rw [(mem copies _ _).mp hx,(mem copies _ _).mp hy,sp_eq (Nat.le_of_lt hi),sp_eq hi]
    exact Or.inl (.spine_step i hi)
  clique i _ _ x hx y hy ne := Or.inr
    ⟨((mem copies _ _).mp hx).trans ((mem copies _ _).mp hy).symm,ne⟩

theorem spine_total {n : Nat} (f : Nat → Nat) :
    total (finList n) (fun i => f i.val) = sum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finList,total_append,total_map,sum_step]
    change total (finList n) (fun i => f i.val) + (f n + 0) = _
    rw [ih,Nat.add_zero]

def words (C : Board (X L)) := total (allWordVerts L) (fun x => total (fibre copies x) C)

theorem partition (hL : 4 ≤ L) (C : Board (X L)) :
    mass (H hL) C = (path hL).baseMass C + words C := by
  let f := fun i => total (fibre copies (sp L i)) C
  change total ((allSpineVerts L ++ allWordVerts L).flatMap (fibre copies)) _ = _
  rw [total_flat,total_append,allSpineVerts,total_map]
  have eq : total (finList (DParam L+1)) (fun i => total
        (fibre copies (JVert.spine (L:=L) i.val (by omega))) C) = sum (DParam L+1) f := by
    rw [← spine_total]
    exact total_congr (fun i _ => by unfold f; rw [sp_eq (show i.val ≤ DParam L by omega)])
  rw [eq,sum_step]
  have hz : f (DParam L) = C (path hL).z := by
    change total ((path hL).l _) C = _
    rw [(path hL).finish]; simp
  have ho : f 0 = C (path hL).o := by
    change total ((path hL).l 0) C = _
    rw [(path hL).start]; simp
  have add (n : Nat) : sum (n+1) f = f 0 + sum n ((path hL).base C) := by
    induction n with
    | zero => simp [sum]
    | succ n ih =>
      rw [sum_step,ih,sum_step n,Nat.add_assoc]
      rfl
  have hd := (fits hL).2.1.long
  have e := add (DParam L-1)
  rw [show DParam L-1+1=DParam L by omega] at e
  rw [e,ho,hz]
  unfold Chain.baseMass words
  omega

theorem order (hL : 4 ≤ L) : (H hL).order = FParam L := by
  have he := partition hL (fun _ => 1)
  unfold Chain.baseMass Chain.base words at he
  simp only [mass,total_const,Nat.mul_one,Chain.row,path,length] at he
  have hd := (fits hL).2.1.long
  have hs : sum (DParam L-1) (fun i => copies (sp L (i+1))) =
      (DParam L-1)*w L + extra L := by
    apply Eq.trans _ (congrArg (· + extra L) (total_const (List.range (DParam L-1)) (w L) |>.trans
      (by rw [List.length_range])))
    unfold sum
    have he' : total (List.range (DParam L-1)) (fun i => copies (sp L (i+1))) =
        total (List.range (DParam L-1)) (fun i => w L + if i = 0 then extra L else 0) := by
      apply total_congr
      intro i hi
      have := List.mem_range.mp hi
      rw [sp_eq (by omega)]
      simp [copies,show i+1 ≠ DParam L by omega]
    rw [he',total_add,total_ite_eq List.nodup_range (List.mem_range.mpr (by omega : 0 < DParam L-1))]
  have ht : total (allWordVerts L) copies = T L := by
    apply total_congr
    intro v hv
    unfold allWordVerts at hv
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hv
    split at h
    · obtain ⟨w,hw,_,rfl⟩ := (BipartiteSquare.mem_wordsAtRank_iff ..).mp h
      rfl
    contradiction
  rw [hs,ht] at he
  have := (fits hL).2.2
  unfold Graph.order
  omega
end Tower
