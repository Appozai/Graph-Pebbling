import CoverTransfer
import PortPrice
open GraphPebbling.Core GraphPebbling.PaperE
open BipartiteSquare (finList finList_length finList_nodup mem_finList)
namespace CliqueLift

theorem total_map {V U : Type} (l : List V) (f : V → U) (g : U → Nat) :
    total (l.map f) g = total l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem total_flat {V U : Type} (l : List V) (f : V → List U) (g : U → Nat) :
    total (l.flatMap f) g = total l (fun x => total (f x) g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [total_append,ih]

variable {V : Type} (n : V → Nat)
abbrev Copy := (v : V) × Fin (n v)
def fibre (x : V) : List (Copy n) := (finList (n x)).map (fun j => ⟨x,j⟩)

@[simp] theorem length (x : V) : (fibre n x).length = n x := by simp [fibre,finList_length]
theorem mem (v : Copy n) (x : V) : v ∈ fibre n x ↔ v.1 = x := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    rfl
  · cases v with
    | mk y k =>
      intro h
      change y = x at h
      subst y
      exact List.mem_map.mpr ⟨k,mem_finList _,rfl⟩

theorem unique (l : List V) (hd : l.Nodup) : (l.flatMap (fibre n)).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih hd.2,?_⟩
    · apply BipartiteSquare.nodup_map_inj _ (finList_nodup _)
      intro a b h; cases h; rfl
    intro a ha b hb he
    subst b
    obtain ⟨y,hy,hb⟩ := List.mem_flatMap.mp hb
    have h := ((mem n _ _).mp ha).symm.trans ((mem n _ _).mp hb)
    exact hd.1 (h.symm ▸ hy)

def graph (G : Graph V) : Graph (Copy n) where
  verts := G.verts.flatMap (fibre n)
  nodup := unique n _ G.nodup
  complete x := List.mem_flatMap.mpr ⟨x.1,G.complete _,(mem n x _).mpr rfl⟩
  adj x y := G.adj x.1 y.1 ∨ (x.1 = y.1 ∧ x ≠ y)
  symm := by
    rintro x y (h|⟨h,k⟩)
    · exact .inl (G.symm h)
    · exact .inr ⟨h.symm,Ne.symm k⟩
  irrefl x := by rintro (h|⟨_,h⟩); exact G.irrefl _ h; exact h rfl

def first (pos : ∀ v, 0 < n v) (v : V) : Copy n := ⟨v,⟨0,pos v⟩⟩

theorem singleton {v : V} (a : Copy n) (ha : a.1 = v) (hs : n v = 1) :
    fibre n v = [a] := by
  have h := (mem n a v).mpr ha
  have e := (length n v).trans hs
  cases hl : fibre n v with
  | nil => rw [hl] at h; contradiction
  | cons x l =>
    rw [hl] at h e
    have : l = [] := by simpa using e
    subst l
    rw [List.mem_singleton] at h; rw [h]

theorem cover (G : Graph V) (pos : ∀ v, 0 < n v) :
    IsWeakCover (graph n G) G Sigma.fst where
  surj v := ⟨first n pos v,rfl⟩
  map_adj := by
    rintro u v (e|⟨e,_⟩)
    · exact .inr e
    · exact .inl e

theorem connected {G : Graph V} (pos : ∀ v, 0 < n v) (h : Connected G) :
    Connected (graph n G) := by
  intro x y
  have one (x : Copy n) : ∃ d, WalkLen (graph n G) x (first n pos x.1) d := by
    by_cases e : x = first n pos x.1
    · exact ⟨0,by rw [← e]; exact .refl x⟩
    exact ⟨1,WalkLen.step (v:=first n pos x.1) (Or.inr ⟨rfl,e⟩) (.refl _)⟩
  have lift {u v : V} {d} (a : WalkLen G u v d) :
      WalkLen (graph n G) (first n pos u) (first n pos v) d := by
    induction a with
    | refl => exact .refl _
    | @step u v w d e _ ih => exact WalkLen.step (v:=first n pos v) (Or.inl e) ih
  obtain ⟨_,a⟩ := one x
  obtain ⟨_,b⟩ := one y
  obtain ⟨_,c⟩ := h x.1 y.1
  exact ⟨_,walkLen_trans (walkLen_trans a (lift c)) (walkLen_symm b)⟩

theorem lift_play [DecidableEq V] [DecidableEq (Copy n)] {G : Graph V}
    (s : V → Copy n) (hs : ∀ v, (s v).1 = v)
    {B : Board V} {C : Board (Copy n)} (hb : ∀ v, B v ≤ C (s v))
    {z : V} (win : Solves G B z) : Solves (graph n G) C (s z) := by
  have map : ∀ {u v}, G.adj u v → s u = s v ∨ (graph n G).adj (s u) (s v) := by
    intro u v h
    exact .inr (.inl (by rw [hs,hs]; exact h))
  have le : leBoard (pushBoard G s B) C := by
    intro x
    have eq : total G.verts (fun v => if s v = x then B v else 0) =
        total G.verts (fun v => if v = x.1 then (if s x.1 = x then B x.1 else 0) else 0) := by
      apply total_congr
      intro v _
      by_cases h : v = x.1
      · simp [h]
      have hv : s v ≠ x := fun e => h ((hs v).symm.trans (congrArg Sigma.fst e))
      simp [hv,h]
    unfold pushBoard
    rw [eq,total_ite_eq G.nodup (G.complete _)]
    split
    · rename_i e; have := hb x.1; rwa [e] at this
    · omega
  obtain ⟨E,r,w⟩ := win
  obtain ⟨A,hr,ha⟩ := weakHom_reach map r
  exact solves_mono _ le ⟨A,hr,Nat.le_trans w
    (Nat.le_trans (pushBoard_ge_point G s E z) (ha (s z)))⟩

end CliqueLift
