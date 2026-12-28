import ParityBill
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Parity
set_option maxHeartbeats 1600000
variable {D m l : Nat} {s : Fin (D-3) → Nat}

theorem unmap {X Y : Type} {f : X → Y} {xs : List X} (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 (List.mem_map.mpr ⟨x,hx,rfl⟩),ih h.2⟩

theorem execute (A B : Board (V s m l)) (xs : List (Fin m))
    (nd : xs.Nodup) (good : ∀ i ∈ xs, (row B i).bonus = 1)
    (out : V s m l) (shape : out = .vx ∨ ∃ j, j ∉ xs ∧ out=port j) (odd : B out%2=1)
    (pairs : 2*xs.length+1 ≤ botPool B) :
    ∃ n ≤ xs.length, ∃ C, ZeroLossReachN (G s m l) n B C ∧
      xs.length ≤ total (rows (R A C)) Row.improved := by
  have hout : tag xs out = none := by
    rcases shape with rfl|⟨j,nj,rfl⟩
    · rfl
    simp [tag,nj]
  let f := tag (s:=s) (l:=l) xs
  obtain ⟨es,cost,stock,sep,ndst,incl,par⟩ := flip f xs (pool B) (fun i => (row (R A B) i).odd)
    (fun y _ => valid_tag xs y) nd (by rw [pool_size]; exact pairs)
  let edges := es.map (fun e => (e.1,enter out e.2))
  let src := edges.map Prod.fst
  let dst := edges.map Prod.snd
  have sf : src = es.map Prod.fst := by simp [src,edges,List.map_map,Function.comp_def]
  have tf : dst = (es.map Prod.snd).map (enter out) := by simp [dst,edges,List.map_map,Function.comp_def]
  have slots : dst.map f = es.map Prod.snd := by
    rw [tf,List.map_map]
    have aux (cs : List (Option (Fin m))) (sub : ∀ c ∈ cs, c ∈ none::xs.map some) :
        cs.map (f ∘ enter out) = cs := by
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        rw [List.map_cons,ih (fun y h => sub y (.tail _ h))]
        exact congrArg (· :: cs) (enter_tag hout (sub c (.head _)))
    exact aux _ incl
  have n : dst.Nodup := unmap (f:=f) (by rw [slots]; exact ndst)
  have bound (x) : src.count x ≤ tokens B x := by rw [sf,←count_pool];exact stock x
  have adj : ∀ e ∈ edges, (G s m l).adj e.1 e.2 := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    have mem : p.1 ∈ es.map Prod.fst := List.mem_map.mpr ⟨_,hp,rfl⟩
    have srcB : p.1 ∈ pool B := List.count_pos_iff.mp
      (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr mem) (stock p.1))
    exact adjacent B xs out shape srcB (incl _ (List.mem_map.mpr ⟨_,hp,rfl⟩)) (sep _ hp)
  have dests (v) (hv : v ∈ dst) : B v%2=1 ∧ ∀ j, v ≠ .mid j := by
    rw [tf] at hv
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    cases c with
    | none =>
      refine ⟨odd,?_⟩
      rcases shape with rfl|⟨_,_,rfl⟩ <;> simp [enter,port]
    | some i =>
      have k : i ∈ xs := by simpa using (incl _ hc)
      exact ⟨(eligible B i (good _ k)).2 0,by simp [enter,port]⟩
  obtain ⟨C,path,bal⟩ := route B edges adj
    (fun x => Nat.le_trans (bound x) (tokens_le B x)) n (fun x hx => (dests x hx).1)
  have pay (x) : R A C x + src.count x = R A B x + dst.count x := by
    have b : C x/2 + src.count x = B x/2 + dst.count x := (bal x).1
    unfold R addBoard halfFloor; omega
  have fixed (j) : R A C (.mid j) = R A B (.mid j) := by
    have z := bound (.mid j)
    change src.count (.mid j) ≤ 0 at z
    have nv : LambdaVert.mid j ∉ dst := fun h => (dests _ h).2 j rfl
    have a := pay (.mid j)
    rw [List.count_eq_zero.mpr nv] at a; omega
  refine ⟨_,by simpa [edges] using cost,C,path,?_⟩
  unfold rows;rw [sum_map];apply length_le xs nd
  intro i hi
  apply row_gain hi (eligible B i (good i hi)).1 (R A B) (R A C) src dst fixed pay
  have sh : src.map f = es.map (fun e => f e.1) := by rw [sf,List.map_map];rfl
  change ((row (R A B) i).odd + (src.map f).count (some i) + (dst.map f).count (some i))%2=1
  rw [slots,sh]
  exact par i hi

theorem improve (A B : Board (V s m l)) (d : Nat)
    (good : d ≤ total (rows B) Row.bonus) (pairs : 2*d+1 ≤ botPool B)
    (apex : total (rows B) Row.bonus = d → B .vx%2 = 1) :
    ∃ n ≤ d, ∃ C, ZeroLossReachN (G s m l) n B C ∧ d ≤ total (rows (R A C)) Row.improved := by
  unfold rows at *
  rw [sum_map] at good apex
  obtain ⟨ys,ny,eq,valid⟩ := select (xs:=ids m) (List.nodup_finRange _)
    (fun i => (row B i).bonus) (fun i => Nat.le_trans (row B i).caps.1 (row B i).caps.2.1)
  let xs := ys.take d
  have len : xs.length=d := by simp [xs];omega
  have ok (i) (h : i ∈ xs) := valid i (List.mem_of_mem_take h)
  have ex : ∃ out : V s m l, (out = .vx ∨ ∃ j, j ∉ xs ∧ out=port j) ∧ B out%2=1 := by
    by_cases z : ys.length=d
    · exact ⟨_,.inl rfl,apex (eq.symm.trans z)⟩
    have sub : ¬ ys ⊆ xs := fun h => by have := List.Nodup.length_le_of_subset ny h; omega
    have a : ∃ j ∈ ys, j ∉ xs := by
      apply Classical.byContradiction
      intro h; apply sub
      intro j hj; exact Classical.byContradiction fun no => h ⟨j,hj,no⟩
    obtain ⟨j,hj,nj⟩ := a
    exact ⟨port j,.inr ⟨j,nj,rfl⟩,(eligible B j (valid j hj)).2 0⟩
  obtain ⟨out,shape,h⟩ := ex
  rw [←len]
  exact execute A B xs (take_nd ny _) ok out shape h (by rw [len];exact pairs)
end Parity
