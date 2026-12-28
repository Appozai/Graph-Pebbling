import SiteSweep
import BlockApply
open GraphPebbling.Core GraphPebbling.PaperD LayerMoves ArmCount
namespace WideAll.AllSites
set_option maxHeartbeats 2000000
variable {D : Nat} {spec : Profile D}

def bottom (C : Board (V spec)) := fun x => low (single x (C x))

theorem split (C : Board (V spec)) :
    addBoard (bottom C) (load C (upper spec)) = C := by
  funext x; unfold addBoard bottom; rw [load_val,Nat.add_comm,←split_mass,mass_single]

theorem on_base (C : Board (V spec)) {x} (hx : Base x) : bottom C x = C x := low_single hx _

theorem low_score (C : Board (V spec)) :
    low (rounded C) = midPairs C + total (Blocks.rows C) BlockCost.Row.odd + botPool C + C .vx%2 := by
  have h : ceilHalfMass (G spec) C = mass (G spec) (rounded C) := rfl
  rw [split_mass] at h
  have u : total (upper spec) (rounded C) = (C .v0+1)/2 +
      total (Blocks.ids (D-3)) (fun j => upPairs C j + upOdds C j) := by
    rw [sum_prefix]
    apply congrArg (fun z => (C .v0+1)/2+z)
    apply total_congr
    intro j _
    unfold upPairs upOdds rounded
    rw [←total_add]
    apply total_congr; intro x _; change (C (.up j x)+1)/2 = C (.up j x)/2 + C (.up j x)%2; omega
  rw [u] at h
  have e := Blocks.ceil_eq C (Nat.le_refl _)
  change ceilHalfMass (G spec) C = _ at e
  omega

theorem buy (C : Board (V spec)) (a : Nat) (small : a ≤ m D)
    (need : a ≤ low (rounded C) - (6*m D+1)) :
    ∃ f : I D → Nat, a ≤ midPairs C + total (ids D) f ∧
      total (ids D) (fun i => Blocks.fee C i (f i)) ≤ botPool C := by
  by_cases h : a ≤ midPairs C
  · exact ⟨fun _ => 0,by omega,by simp [Blocks.fee,Blocks.charge,total_const]⟩
  let u := a - midPairs C
  have len : (Blocks.rows C).length = m D := Blocks.length_rows C
  have b : u ≤ (Blocks.rows C).length := by unfold u; omega
  obtain ⟨ks,ok,sum,cost⟩ := BlockCost.allocate (Blocks.rows C) u (by omega)
  obtain ⟨f,count,price⟩ := Blocks.multB C (Nat.le_refl _) ks ok
  change total (ids D) f = _ at count
  change total (ids D) (fun i => Blocks.fee C i (f i)) = _ at price
  refine ⟨f,by unfold u at sum; omega,?_⟩
  have s := total_le_total (xs:=Blocks.rows C) (f:=BlockCost.Row.hasSingle) (g:=fun _ => 1)
    (fun x _ => x.caps.2.1)
  rw [total_const,Nat.mul_one] at s
  have bc := total_le_total (xs:=Blocks.rows C) (f:=BlockCost.Row.bonus) (g:=BlockCost.Row.hasSingle)
    (fun x _ => x.caps.1)
  have := low_score C
  unfold u at *
  omega

theorem stock_aim {α : Type} [DecidableEq α] {J : Graph α} (E : Board α)
    (l t : List α) (nd : l.Nodup) (adj : ∀ x ∈ l, ∀ y ∈ t, J.adj x y) :
    Aim J E t (pairs E l) := by
  have hl : leBoard (load E l) E := by
    clear adj
    induction l with
    | nil => intro x; exact Nat.zero_le _
    | cons a l ih =>
      rw [List.nodup_cons] at nd
      intro x
      by_cases p : x=a
      · subst x
        have z : load E l a = 0 := by
          have no := nd.1
          clear ih nd
          induction l with
          | nil => rfl
          | cons b l ih =>
            simp at no
            simp [load,addBoard,single,no.1,ih no.2]
        simp [load,addBoard,z,single]
      simpa [load,addBoard,single,p] using ih nd.2 x
  suffices ha : Aim J (load E l) t (pairs E l) from
    fun v hv hm => coversDist_mono _ hl (ha v hv hm)
  clear hl nd
  induction l with
  | nil =>
    intro v hv _
    have : v=[] := List.eq_nil_of_length_eq_zero hv
    subst v; exact covers_id _ _
  | cons x l ih =>
    exact aim_add (aim_site x (adj x (by simp)) _) (ih (fun u hu => adj u (by simp [hu])))

theorem foundation (hD : 4 ≤ D) (C : Board (V spec)) :
    ∃ y, Aim (G spec) (bottom C) (layer spec (D-3) (Nat.le_refl _)) y ∧
    (m D ≤ y ∨ low (rounded C) ≤ 6*m D+1+y) := by
  let a := min (m D) (low (rounded C) - (6*m D+1))
  obtain ⟨f,ge,cap⟩ := buy C a (Nat.min_le_left ..) (Nat.min_le_right ..)
  let l := (ids D).map (fun i => (LambdaVert.mid i : V spec))
  let t := layer spec (D-3) (Nat.le_refl _)
  let vs := l ++ (ids D).flatMap (groups spec) ++ [.vx]
  have hc : total (ids D) (fun i =>
      let r := 2*f i - C (.mid i)%2
      r + (r-grpPairs C i-grpOdds C i)) ≤ botPool C := by
    simpa only [Blocks.fee,Blocks.charge,Blocks.bit,Blocks.topHalf,Nat.sub_sub,Nat.add_assoc] using cap
  obtain ⟨E,play,bound⟩ := BlockCost.activate C f hc
  have p : Reach (G spec) (fun v => if v ∈ vs then C v else 0) E := play
  have sub : leBoard (fun v => if v ∈ vs then C v else 0) (bottom C) := by
    intro v; dsimp only; split
    · rename_i hv
      apply Nat.le_of_eq; symm; apply on_base C
      rcases List.mem_append.mp hv with h | h
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact middle _
        obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h; exact bot hi
      obtain rfl := List.mem_singleton.mp h; exact apexB
    exact Nat.zero_le _
  have nd : l.Nodup := by
    suffices ∀ xs : List (I D), xs.Nodup → (xs.map (fun i => (LambdaVert.mid i : V spec))).Nodup from
      this _ (List.nodup_finRange _)
    intro xs hn
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      rw [List.nodup_cons] at hn
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih hn.2⟩
      intro h
      obtain ⟨y,hy,e⟩ := List.mem_map.mp h
      injection e with e; exact hn.1 (e ▸ hy)
  have shoot := stock_aim (J:=G spec) E l t nd (fun x hx y hy => (G spec).symm (mid_link hD y hy x hx))
  have pe : pairs E l = midPairs E := sum_map _ _ _
  rw [pe] at shoot
  refine ⟨midPairs E,fun v hv hm => coversDist_mono _ sub
    (chain (show CoversDist (G spec) _ E from ⟨_,p,leBoard_refl _⟩) (shoot v hv hm)),?_⟩
  change midPairs C + total (ids D) f ≤ midPairs E at bound
  unfold a at ge
  omega
end WideAll.AllSites
