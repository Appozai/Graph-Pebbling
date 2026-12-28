import Tower
open GraphPebbling.Core LayerMoves LayerMoves.Chain CliqueLift
open BipartiteSquare (JVert Word FParam DParam hParam p0 pD allWordVerts
  hParam_ge DParam_ge JUp allWords wordsAtRank finList)
namespace Tower
set_option maxHeartbeats 1800000
variable {L : Nat} (hL : 4 ≤ L)

def cap (C : Board (X L)) (x : X L) := min (if x.1.rank = 8 then 5 else 1) (C x)
def Good (p : Port (path hL)) := ∀ C, p.loss C ≤ total p.sites (cap C)

theorem sat (C : Board (X L)) (l : List (X L)) :
    odds C l ≤ total l (cap C) := by
  apply total_le_total
  intro x _
  unfold cap; split <;> omega

theorem goodFive {i z l lo hi len edge link}
    (hz : z.1.rank = 8) :
    Good hL (.five i lo hi z l len edge link) := by
  intro C
  have ha := sat C l
  have hb := odds_le C l
  simp only [Port.sites,Port.loss,total_cons,count C l]
  have hc : cap C z = min 5 (C z) := by simp [cap,hz]
  omega

abbrev normalRank (j : Nat) (lo : 7 ≤ j) (hi : j ≤ DParam L - 1)
    (ws : List (Word L)) (C : Board (X L)) :=
  total (wordsAtRank j lo hi ws) (fun v => total (fibre copies v) C)

theorem simple (j : Nat) (lo : 7 ≤ j) (hi : j ≤ DParam L - 1)
    (other : j ≠ 7 ∧ j ≠ 8) (ws : List (Word L)) :
    ∃ ps : List (Port (path hL)), (∀ p ∈ ps, Good hL p) ∧
      ∀ C, tailMass ps C = normalRank j lo hi ws C := by
  induction ws with
  | nil => exact ⟨[],by simp,fun _ => rfl⟩
  | cons u us ih =>
    obtain ⟨ps,hp,he⟩ := ih
    by_cases ok : u.letters.length ≤ max 1 (j/hParam L)
    · let v := JVert.word j lo hi u ok
      let z := first copies (pos hL) v
      have edge : ∀ x ∈ (path hL).row (j-2), (H hL).adj x z := by
        intro x hx
        apply Or.inl
        have e := (mem copies x (sp L (j-2+1))).mp hx
        rw [e,show j-2+1=j-1 by omega,sp_eq (by omega)]
        exact Or.inl (.spine_to_word j lo hi other.2 u ok)
      let p : Port (path hL) := .one (j-2) (by omega) (by omega) z edge
      have g : Good hL p := by
        intro C
        simp only [p,Port.loss,Port.sites,total_cons,total_nil,cap]
        split <;> omega
      have eq : fibre copies v = [z] := singleton copies z rfl (by
        change copies (JVert.word j lo hi u ok) = 1
        simp [copies,weight,JVert.rank,other.1])
      refine ⟨p::ps,by simp [g]; exact hp,?_⟩
      intro C
      simp only [tailMass,normalRank,total_cons,wordsAtRank,ok,dite_true] at *
      rw [he C]
      change total [z] C + _ = total (fibre copies v) C + _
      rw [eq]
    · exact ⟨ps,hp,fun C => by simpa [normalRank,wordsAtRank,ok] using he C⟩

theorem grouped (hi : 8 ≤ DParam L - 1) (ws : List (Word L)) :
    ∃ ps : List (Port (path hL)), (∀ p ∈ ps, Good hL p) ∧
      ∀ C, tailMass ps C = normalRank 8 (by decide) hi ws C +
        normalRank 7 (by decide) (by omega) ws C := by
  have hh := hParam_ge hL
  have hd := DParam_ge hL
  have e7 : 7 / hParam L = 0 := Nat.div_eq_of_lt (by omega)
  have e8 : 8 / hParam L = 0 := Nat.div_eq_of_lt (by omega)
  induction ws with
  | nil => exact ⟨[],by simp,fun _ => rfl⟩
  | cons u us ih =>
    obtain ⟨ps,hp,he⟩ := ih
    by_cases ok : u.letters.length ≤ 1
    · have ok7 : u.letters.length ≤ max 1 (7/hParam L) := Nat.le_trans ok (Nat.le_max_left ..)
      have ok8 : u.letters.length ≤ max 1 (8/hParam L) := Nat.le_trans ok (Nat.le_max_left ..)
      let v := JVert.word 7 (by decide) (by omega) u ok7
      let t := JVert.word 8 (by decide) hi u ok8
      let z := first copies (pos hL) t
      let l := fibre copies v
      have len : l.length = 4 := length copies v
      have edge : ∀ x ∈ (path hL).row 5, ∀ y ∈ l, (H hL).adj x y := by
        intro x hx y hy
        apply Or.inl
        rw [(mem copies x (sp L 6)).mp hx,(mem copies y v).mp hy,sp_eq (by omega)]
        exact Or.inl (.spine_to_word 7 (by decide) (by omega) (by decide) u ok7)
      have link : ∀ y ∈ l, (H hL).adj z y := by
        intro y hy
        apply Or.inl
        rw [(mem copies y v).mp hy]
        exact Or.inr (.word_repeat 7 (by decide) hi u ok7 ok8)
      let p : Port (path hL) := .five 5 (by decide) (by omega) z l len edge link
      have g : Good hL p := goodFive hL (z:=z) rfl
      have eq : fibre copies t = [z] := singleton copies z rfl rfl
      refine ⟨p::ps,by simp [g]; exact hp,?_⟩
      intro C
      simp only [tailMass,normalRank,total_cons,wordsAtRank,ok7,ok8,dite_true] at *
      rw [he C]
      change total (z::l) C + _ = (total (fibre copies t) C + _) + (total l C + _)
      rw [eq,total_cons,total_cons,total_nil]
      omega
    · have n7 : ¬u.letters.length ≤ max 1 (7/hParam L) := by rw [e7]; omega
      have n8 : ¬u.letters.length ≤ max 1 (8/hParam L) := by rw [e8]; omega
      exact ⟨ps,hp,fun C => by simpa [normalRank,wordsAtRank,n7,n8] using he C⟩

def block (i : Fin (DParam L)) (C : Board (X L)) :=
  if hj : 7 ≤ i.val then normalRank i.val hj (by omega) (allWords L) C else 0

theorem block_sum (C : Board (X L)) :
    words C = total (finList (DParam L)) (fun i => block i C) := by
  unfold words allWordVerts
  rw [total_flat]
  apply total_congr
  intro i _
  unfold block
  split <;> rfl

theorem arrangement :
    ∃ ps : List (Port (path hL)), Layout (path hL) ps ∧ ∀ C, tailLoss ps C ≤ words (cap C) := by
  have hh := hParam_ge hL
  have hd := DParam_ge hL
  let a : Fin (DParam L) := ⟨7,by omega⟩
  let b : Fin (DParam L) := ⟨8,by omega⟩
  have ha : a.val = 7 := rfl
  have hb : b.val = 8 := rfl
  have hab : a ≠ b := fun e => by have := congrArg Fin.val e; omega
  have each (i : Fin (DParam L)) :
      ∃ ps : List (Port (path hL)), (∀ p ∈ ps, Good hL p) ∧
        ∀ C, tailMass ps C + (if i = a then block a C else 0) =
        block i C + (if i = b then block a C else 0) := by
    by_cases e : i = a
    · subst i; exact ⟨[],by simp,fun C => by simp [tailMass,hab]⟩
    by_cases e' : i = b
    · subst i
      obtain ⟨ps,hp,he⟩ := grouped hL (by omega) (allWords L)
      refine ⟨ps,hp,fun C => ?_⟩
      rw [ite_eq_right e,ite_eq_left rfl,Nat.add_zero,he]
      simp only [block,ha,hb,show 7 ≤ 8 by decide,Nat.le_refl,dite_true]
    by_cases lo : 7 ≤ i.val
    · have other : i.val ≠ 7 ∧ i.val ≠ 8 :=
        ⟨fun h => e (Fin.ext h),fun h => e' (Fin.ext h)⟩
      obtain ⟨ps,hp,he⟩ := simple hL i.val lo (by omega) other (allWords L)
      exact ⟨ps,hp,fun C => by simp [e,e',he,block,lo]⟩
    · exact ⟨[],by simp,fun C => by simp [tailMass,block,e,e',lo]⟩
  let part i := Classical.choose (each i)
  have spec i := Classical.choose_spec (each i)
  let ps := (finList (DParam L)).flatMap part
  have he (C : Board (X L)) : tailMass ps C = words C := by
    have hc := total_congr (xs:=finList (DParam L)) (fun i _ => (spec i).2 C)
    rw [total_add,total_add,total_ite_eq (BipartiteSquare.finList_nodup _) (BipartiteSquare.mem_finList a),
      total_ite_eq (BipartiteSquare.finList_nodup _) (BipartiteSquare.mem_finList b)] at hc
    unfold tailMass ps
    rw [total_flat,block_sum]
    exact Nat.add_right_cancel hc
  refine ⟨ps,⟨fun C => by rw [he,partition],order hL⟩,?_⟩
  intro C
  rw [← he]
  apply total_le_total
  intro p hp
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
  exact (spec i).1 p hi C

end Tower
