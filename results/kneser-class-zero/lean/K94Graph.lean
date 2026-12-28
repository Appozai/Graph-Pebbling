import PebblingCore
open GraphPebbling.Core
namespace Prepub.K94
set_option maxHeartbeats 40000000
set_option maxRecDepth 6000
abbrev Pt := Fin 126
abbrev Digit := Fin 9
def mask (v : Pt) : Nat :=
  let x := v.val
  (if x < 63 then (if x < 31 then (if x < 15 then (if x < 7 then (if x < 3 then (if x < 1 then 15 else (if x < 2 then 23 else 27)) else (if x < 5 then (if x < 4 then 29 else 30) else (if x < 6 then 39 else 43))) else (if x < 11 then (if x < 9 then (if x < 8 then 45 else 46) else (if x < 10 then 51 else 53)) else (if x < 13 then (if x < 12 then 54 else 57) else (if x < 14 then 58 else 60)))) else (if x < 23 then (if x < 19 then (if x < 17 then (if x < 16 then 71 else 75) else (if x < 18 then 77 else 78)) else (if x < 21 then (if x < 20 then 83 else 85) else (if x < 22 then 86 else 89))) else (if x < 27 then (if x < 25 then (if x < 24 then 90 else 92) else (if x < 26 then 99 else 101)) else (if x < 29 then (if x < 28 then 102 else 105) else (if x < 30 then 106 else 108))))) else (if x < 47 then (if x < 39 then (if x < 35 then (if x < 33 then (if x < 32 then 113 else 114) else (if x < 34 then 116 else 120)) else (if x < 37 then (if x < 36 then 135 else 139) else (if x < 38 then 141 else 142))) else (if x < 43 then (if x < 41 then (if x < 40 then 147 else 149) else (if x < 42 then 150 else 153)) else (if x < 45 then (if x < 44 then 154 else 156) else (if x < 46 then 163 else 165)))) else (if x < 55 then (if x < 51 then (if x < 49 then (if x < 48 then 166 else 169) else (if x < 50 then 170 else 172)) else (if x < 53 then (if x < 52 then 177 else 178) else (if x < 54 then 180 else 184))) else (if x < 59 then (if x < 57 then (if x < 56 then 195 else 197) else (if x < 58 then 198 else 201)) else (if x < 61 then (if x < 60 then 202 else 204) else (if x < 62 then 209 else 210)))))) else (if x < 94 then (if x < 78 then (if x < 70 then (if x < 66 then (if x < 64 then 212 else (if x < 65 then 216 else 225)) else (if x < 68 then (if x < 67 then 226 else 228) else (if x < 69 then 232 else 240))) else (if x < 74 then (if x < 72 then (if x < 71 then 263 else 267) else (if x < 73 then 269 else 270)) else (if x < 76 then (if x < 75 then 275 else 277) else (if x < 77 then 278 else 281)))) else (if x < 86 then (if x < 82 then (if x < 80 then (if x < 79 then 282 else 284) else (if x < 81 then 291 else 293)) else (if x < 84 then (if x < 83 then 294 else 297) else (if x < 85 then 298 else 300))) else (if x < 90 then (if x < 88 then (if x < 87 then 305 else 306) else (if x < 89 then 308 else 312)) else (if x < 92 then (if x < 91 then 323 else 325) else (if x < 93 then 326 else 329))))) else (if x < 110 then (if x < 102 then (if x < 98 then (if x < 96 then (if x < 95 then 330 else 332) else (if x < 97 then 337 else 338)) else (if x < 100 then (if x < 99 then 340 else 344) else (if x < 101 then 353 else 354))) else (if x < 106 then (if x < 104 then (if x < 103 then 356 else 360) else (if x < 105 then 368 else 387)) else (if x < 108 then (if x < 107 then 389 else 390) else (if x < 109 then 393 else 394)))) else (if x < 118 then (if x < 114 then (if x < 112 then (if x < 111 then 396 else 401) else (if x < 113 then 402 else 404)) else (if x < 116 then (if x < 115 then 408 else 417) else (if x < 117 then 418 else 420))) else (if x < 122 then (if x < 120 then (if x < 119 then 424 else 432) else (if x < 121 then 449 else 450)) else (if x < 124 then (if x < 123 then 452 else 456) else (if x < 125 then 464 else 480)))))))

def elements (v : Pt) (i : Digit) := (mask v).testBit i.val
def allMasks := (List.range 512).filter fun x =>
  ((List.range 9).filter fun i => x.testBit i).length == 4

theorem masks_complete : (List.finRange 126).map mask = allMasks := by decide
theorem masks_distinct : ((List.finRange 126).map mask).Nodup := by decide

def disj (v w : Pt) := ∀ i, elements v i = true → elements w i = false
def graph : Graph Pt where
  verts := List.finRange 126
  nodup := List.nodup_finRange _
  complete := by simp
  adj := disj
  irrefl := by
    have l : ∀ v, ∃ i, elements v i = true := by decide
    intro v h
    obtain ⟨i,e⟩ := l v
    have := h i e; simp [e] at this
  symm := by
    intro x y h i p
    cases e : elements x i
    · rfl
    · have := h i e; simp [p] at this

theorem graph_order : graph.order = 126 := by simp [Graph.order,graph]

def rot (v : Pt) : Pt :=
  let x := v.val
  (if x < 63 then (if x < 31 then (if x < 15 then (if x < 7 then (if x < 3 then (if x < 1 then 70 else (if x < 2 then 71 else 72)) else (if x < 5 then (if x < 4 then 73 else 0) else (if x < 6 then 74 else 75))) else (if x < 11 then (if x < 9 then (if x < 8 then 76 else 1) else (if x < 10 then 77 else 78)) else (if x < 13 then (if x < 12 then 2 else 79) else (if x < 14 then 3 else 4)))) else (if x < 23 then (if x < 19 then (if x < 17 then (if x < 16 then 80 else 81) else (if x < 18 then 82 else 5)) else (if x < 21 then (if x < 20 then 83 else 84) else (if x < 22 then 6 else 85))) else (if x < 27 then (if x < 25 then (if x < 24 then 7 else 8) else (if x < 26 then 86 else 87)) else (if x < 29 then (if x < 28 then 9 else 88) else (if x < 30 then 10 else 11))))) else (if x < 47 then (if x < 39 then (if x < 35 then (if x < 33 then (if x < 32 then 89 else 12) else (if x < 34 then 13 else 14)) else (if x < 37 then (if x < 36 then 90 else 91) else (if x < 38 then 92 else 15))) else (if x < 43 then (if x < 41 then (if x < 40 then 93 else 94) else (if x < 42 then 16 else 95)) else (if x < 45 then (if x < 44 then 17 else 18) else (if x < 46 then 96 else 97)))) else (if x < 55 then (if x < 51 then (if x < 49 then (if x < 48 then 19 else 98) else (if x < 50 then 20 else 21)) else (if x < 53 then (if x < 52 then 99 else 22) else (if x < 54 then 23 else 24))) else (if x < 59 then (if x < 57 then (if x < 56 then 100 else 101) else (if x < 58 then 25 else 102)) else (if x < 61 then (if x < 60 then 26 else 27) else (if x < 62 then 103 else 28)))))) else (if x < 94 then (if x < 78 then (if x < 70 then (if x < 66 then (if x < 64 then 29 else (if x < 65 then 30 else 104)) else (if x < 68 then (if x < 67 then 31 else 32) else (if x < 69 then 33 else 34))) else (if x < 74 then (if x < 72 then (if x < 71 then 105 else 106) else (if x < 73 then 107 else 35)) else (if x < 76 then (if x < 75 then 108 else 109) else (if x < 77 then 36 else 110)))) else (if x < 86 then (if x < 82 then (if x < 80 then (if x < 79 then 37 else 38) else (if x < 81 then 111 else 112)) else (if x < 84 then (if x < 83 then 39 else 113) else (if x < 85 then 40 else 41))) else (if x < 90 then (if x < 88 then (if x < 87 then 114 else 42) else (if x < 89 then 43 else 44)) else (if x < 92 then (if x < 91 then 115 else 116) else (if x < 93 then 45 else 117))))) else (if x < 110 then (if x < 102 then (if x < 98 then (if x < 96 then (if x < 95 then 46 else 47) else (if x < 97 then 118 else 48)) else (if x < 100 then (if x < 99 then 49 else 50) else (if x < 101 then 119 else 51))) else (if x < 106 then (if x < 104 then (if x < 103 then 52 else 53) else (if x < 105 then 54 else 120)) else (if x < 108 then (if x < 107 then 121 else 55) else (if x < 109 then 122 else 56)))) else (if x < 118 then (if x < 114 then (if x < 112 then (if x < 111 then 57 else 123) else (if x < 113 then 58 else 59)) else (if x < 116 then (if x < 115 then 60 else 124) else (if x < 117 then 61 else 62))) else (if x < 122 then (if x < 120 then (if x < 119 then 63 else 64) else (if x < 121 then 125 else 65)) else (if x < 124 then (if x < 123 then 66 else 67) else (if x < 125 then 68 else 69)))))))
def inv (v : Pt) : Pt :=
  let x := v.val
  (if x < 63 then (if x < 31 then (if x < 15 then (if x < 7 then (if x < 3 then (if x < 1 then 4 else (if x < 2 then 8 else 11)) else (if x < 5 then (if x < 4 then 13 else 14) else (if x < 6 then 18 else 21))) else (if x < 11 then (if x < 9 then (if x < 8 then 23 else 24) else (if x < 10 then 27 else 29)) else (if x < 13 then (if x < 12 then 30 else 32) else (if x < 14 then 33 else 34)))) else (if x < 23 then (if x < 19 then (if x < 17 then (if x < 16 then 38 else 41) else (if x < 18 then 43 else 44)) else (if x < 21 then (if x < 20 then 47 else 49) else (if x < 22 then 50 else 52))) else (if x < 27 then (if x < 25 then (if x < 24 then 53 else 54) else (if x < 26 then 57 else 59)) else (if x < 29 then (if x < 28 then 60 else 62) else (if x < 30 then 63 else 64))))) else (if x < 47 then (if x < 39 then (if x < 35 then (if x < 33 then (if x < 32 then 66 else 67) else (if x < 34 then 68 else 69)) else (if x < 37 then (if x < 36 then 73 else 76) else (if x < 38 then 78 else 79))) else (if x < 43 then (if x < 41 then (if x < 40 then 82 else 84) else (if x < 42 then 85 else 87)) else (if x < 45 then (if x < 44 then 88 else 89) else (if x < 46 then 92 else 94)))) else (if x < 55 then (if x < 51 then (if x < 49 then (if x < 48 then 95 else 97) else (if x < 50 then 98 else 99)) else (if x < 53 then (if x < 52 then 101 else 102) else (if x < 54 then 103 else 104))) else (if x < 59 then (if x < 57 then (if x < 56 then 107 else 109) else (if x < 58 then 110 else 112)) else (if x < 61 then (if x < 60 then 113 else 114) else (if x < 62 then 116 else 117)))))) else (if x < 94 then (if x < 78 then (if x < 70 then (if x < 66 then (if x < 64 then 118 else (if x < 65 then 119 else 121)) else (if x < 68 then (if x < 67 then 122 else 123) else (if x < 69 then 124 else 125))) else (if x < 74 then (if x < 72 then (if x < 71 then 0 else 1) else (if x < 73 then 2 else 3)) else (if x < 76 then (if x < 75 then 5 else 6) else (if x < 77 then 7 else 9)))) else (if x < 86 then (if x < 82 then (if x < 80 then (if x < 79 then 10 else 12) else (if x < 81 then 15 else 16)) else (if x < 84 then (if x < 83 then 17 else 19) else (if x < 85 then 20 else 22))) else (if x < 90 then (if x < 88 then (if x < 87 then 25 else 26) else (if x < 89 then 28 else 31)) else (if x < 92 then (if x < 91 then 35 else 36) else (if x < 93 then 37 else 39))))) else (if x < 110 then (if x < 102 then (if x < 98 then (if x < 96 then (if x < 95 then 40 else 42) else (if x < 97 then 45 else 46)) else (if x < 100 then (if x < 99 then 48 else 51) else (if x < 101 then 55 else 56))) else (if x < 106 then (if x < 104 then (if x < 103 then 58 else 61) else (if x < 105 then 65 else 70)) else (if x < 108 then (if x < 107 then 71 else 72) else (if x < 109 then 74 else 75)))) else (if x < 118 then (if x < 114 then (if x < 112 then (if x < 111 then 77 else 80) else (if x < 113 then 81 else 83)) else (if x < 116 then (if x < 115 then 86 else 90) else (if x < 117 then 91 else 93))) else (if x < 122 then (if x < 120 then (if x < 119 then 96 else 100) else (if x < 121 then 105 else 106)) else (if x < 124 then (if x < 123 then 108 else 111) else (if x < 125 then 115 else 120)))))))
def swp (v : Pt) : Pt :=
  let x := v.val
  (if x < 63 then (if x < 31 then (if x < 15 then (if x < 7 then (if x < 3 then (if x < 1 then 0 else (if x < 2 then 1 else 2)) else (if x < 5 then (if x < 4 then 4 else 3) else (if x < 6 then 5 else 6))) else (if x < 11 then (if x < 9 then (if x < 8 then 8 else 7) else (if x < 10 then 9 else 11)) else (if x < 13 then (if x < 12 then 10 else 13) else (if x < 14 then 12 else 14)))) else (if x < 23 then (if x < 19 then (if x < 17 then (if x < 16 then 15 else 16) else (if x < 18 then 18 else 17)) else (if x < 21 then (if x < 20 then 19 else 21) else (if x < 22 then 20 else 23))) else (if x < 27 then (if x < 25 then (if x < 24 then 22 else 24) else (if x < 26 then 25 else 27)) else (if x < 29 then (if x < 28 then 26 else 29) else (if x < 30 then 28 else 30))))) else (if x < 47 then (if x < 39 then (if x < 35 then (if x < 33 then (if x < 32 then 32 else 31) else (if x < 34 then 33 else 34)) else (if x < 37 then (if x < 36 then 35 else 36) else (if x < 38 then 38 else 37))) else (if x < 43 then (if x < 41 then (if x < 40 then 39 else 41) else (if x < 42 then 40 else 43)) else (if x < 45 then (if x < 44 then 42 else 44) else (if x < 46 then 45 else 47)))) else (if x < 55 then (if x < 51 then (if x < 49 then (if x < 48 then 46 else 49) else (if x < 50 then 48 else 50)) else (if x < 53 then (if x < 52 then 52 else 51) else (if x < 54 then 53 else 54))) else (if x < 59 then (if x < 57 then (if x < 56 then 55 else 57) else (if x < 58 then 56 else 59)) else (if x < 61 then (if x < 60 then 58 else 60) else (if x < 62 then 62 else 61)))))) else (if x < 94 then (if x < 78 then (if x < 70 then (if x < 66 then (if x < 64 then 63 else (if x < 65 then 64 else 66)) else (if x < 68 then (if x < 67 then 65 else 67) else (if x < 69 then 68 else 69))) else (if x < 74 then (if x < 72 then (if x < 71 then 70 else 71) else (if x < 73 then 73 else 72)) else (if x < 76 then (if x < 75 then 74 else 76) else (if x < 77 then 75 else 78)))) else (if x < 86 then (if x < 82 then (if x < 80 then (if x < 79 then 77 else 79) else (if x < 81 then 80 else 82)) else (if x < 84 then (if x < 83 then 81 else 84) else (if x < 85 then 83 else 85))) else (if x < 90 then (if x < 88 then (if x < 87 then 87 else 86) else (if x < 89 then 88 else 89)) else (if x < 92 then (if x < 91 then 90 else 92) else (if x < 93 then 91 else 94))))) else (if x < 110 then (if x < 102 then (if x < 98 then (if x < 96 then (if x < 95 then 93 else 95) else (if x < 97 then 97 else 96)) else (if x < 100 then (if x < 99 then 98 else 99) else (if x < 101 then 101 else 100))) else (if x < 106 then (if x < 104 then (if x < 103 then 102 else 103) else (if x < 105 then 104 else 105)) else (if x < 108 then (if x < 107 then 107 else 106) else (if x < 109 then 109 else 108)))) else (if x < 118 then (if x < 114 then (if x < 112 then (if x < 111 then 110 else 112) else (if x < 113 then 111 else 113)) else (if x < 116 then (if x < 115 then 114 else 116) else (if x < 117 then 115 else 117))) else (if x < 122 then (if x < 120 then (if x < 119 then 118 else 119) else (if x < 121 then 121 else 120)) else (if x < 124 then (if x < 123 then 122 else 123) else (if x < 125 then 124 else 125)))))))
def height (v : Pt) : Nat :=
  let x := v.val
  (if x < 63 then (if x < 31 then (if x < 15 then (if x < 7 then (if x < 3 then (if x < 1 then 0 else (if x < 2 then 10 else 11)) else (if x < 5 then (if x < 4 then 2 else 1) else (if x < 6 then 11 else 12))) else (if x < 11 then (if x < 9 then (if x < 8 then 12 else 11) else (if x < 10 then 14 else 13)) else (if x < 13 then (if x < 12 then 12 else 4) else (if x < 14 then 3 else 2)))) else (if x < 23 then (if x < 19 then (if x < 17 then (if x < 16 then 10 else 11) else (if x < 18 then 12 else 12)) else (if x < 21 then (if x < 20 then 16 else 14) else (if x < 22 then 13 else 14))) else (if x < 27 then (if x < 25 then (if x < 24 then 13 else 12) else (if x < 26 then 17 else 16)) else (if x < 29 then (if x < 28 then 15 else 15) else (if x < 30 then 14 else 13))))) else (if x < 47 then (if x < 39 then (if x < 35 then (if x < 33 then (if x < 32 then 6 else 5) else (if x < 34 then 4 else 3)) else (if x < 37 then (if x < 36 then 9 else 10) else (if x < 38 then 11 else 11))) else (if x < 43 then (if x < 41 then (if x < 40 then 19 else 13) else (if x < 42 then 12 else 14)) else (if x < 45 then (if x < 44 then 13 else 13) else (if x < 46 then 18 else 18)))) else (if x < 55 then (if x < 51 then (if x < 49 then (if x < 48 then 17 else 16) else (if x < 50 then 15 else 14)) else (if x < 53 then (if x < 52 then 16 else 15) else (if x < 54 then 14 else 13))) else (if x < 59 then (if x < 57 then (if x < 56 then 17 else 18) else (if x < 58 then 18 else 17)) else (if x < 61 then (if x < 60 then 17 else 16) else (if x < 62 then 16 else 16)))))) else (if x < 94 then (if x < 78 then (if x < 70 then (if x < 66 then (if x < 64 then 15 else (if x < 65 then 14 else 8)) else (if x < 68 then (if x < 67 then 7 else 6) else (if x < 69 then 5 else 4))) else (if x < 74 then (if x < 72 then (if x < 71 then 8 else 9) else (if x < 73 then 10 else 10)) else (if x < 76 then (if x < 75 then 10 else 11) else (if x < 77 then 11 else 13)))) else (if x < 86 then (if x < 82 then (if x < 80 then (if x < 79 then 12 else 12) else (if x < 81 then 9 else 10)) else (if x < 84 then (if x < 83 then 11 else 15) else (if x < 85 then 14 else 13))) else (if x < 90 then (if x < 88 then (if x < 87 then 16 else 15) else (if x < 89 then 14 else 14)) else (if x < 92 then (if x < 91 then 8 else 9) else (if x < 93 then 10 else 18))))) else (if x < 110 then (if x < 102 then (if x < 98 then (if x < 96 then (if x < 95 then 19 else 18) else (if x < 97 then 17 else 17)) else (if x < 100 then (if x < 99 then 16 else 15) else (if x < 101 then 16 else 17))) else (if x < 106 then (if x < 104 then (if x < 103 then 16 else 15) else (if x < 105 then 14 else 7)) else (if x < 108 then (if x < 107 then 8 else 9) else (if x < 109 then 9 else 10)))) else (if x < 118 then (if x < 114 then (if x < 112 then (if x < 111 then 19 else 8) else (if x < 113 then 9 else 18)) else (if x < 116 then (if x < 115 then 17 else 7) else (if x < 117 then 8 else 17))) else (if x < 122 then (if x < 120 then (if x < 119 then 16 else 15) else (if x < 121 then 6 else 7)) else (if x < 124 then (if x < 123 then 8 else 7) else (if x < 125 then 6 else 5)))))))

theorem preserves (p : Pt → Pt) (f : Digit → Digit)
    (h : ∀ v i, elements (p v) i = elements v (f i)) :
    ∀ {u v}, graph.adj u v → graph.adj (p u) (p v) := by
  intro u v e i a
  rw [h] at a ⊢
  exact e _ a

def rotation : GraphIso graph graph where
  toFun := rot
  invFun := inv
  left_inv := by decide
  right_inv := by decide
  map_adj := preserves rot (fun i => i+1) (by decide)
  inv_adj := preserves inv (fun i => i+8) (by decide)

def exchange : GraphIso graph graph where
  toFun := swp
  invFun := swp
  left_inv := by decide
  right_inv := by decide
  map_adj := preserves swp (fun i => if i=0 then 1 else if i=1 then 0 else i) (by decide)
  inv_adj := preserves swp (fun i => if i=0 then 1 else if i=1 then 0 else i) (by decide)

def compose (e f : GraphIso graph graph) : GraphIso graph graph where
  toFun v := f.toFun (e.toFun v)
  invFun v := e.invFun (f.invFun v)
  left_inv v := by rw [f.left_inv,e.left_inv]
  right_inv v := by rw [e.right_inv,f.right_inv]
  map_adj h := f.map_adj (e.map_adj h)
  inv_adj h := e.inv_adj (f.inv_adj h)

theorem transitive (v : Pt) : ∃ e : GraphIso graph graph, e.toFun v = 0 := by
  have down : ∀ x : Pt, x=0 ∨ height (rot x) < height x ∨ height (swp x) < height x := by decide
  induction ht : height v using Nat.strongRecOn generalizing v with
  | ind t ih =>
    rcases down v with e|e|e
    · exact ⟨⟨id,id,fun _ => rfl,fun _ => rfl,fun h => h,fun h => h⟩,e⟩
    · obtain ⟨f,h⟩ := ih _ (show height (rot v) < t by omega) _ rfl
      exact ⟨compose rotation f,h⟩
    obtain ⟨f,h⟩ := ih _ (show height (swp v) < t by omega) _ rfl
    exact ⟨compose exchange f,h⟩

#print axioms masks_complete
#print axioms masks_distinct
#print axioms transitive
end Prepub.K94
