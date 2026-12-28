import GateRank
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 160000000
set_option maxRecDepth 7000
abbrev Row := Fin 10
def allRows : List Row := [0,1,2,3,4,5,6,7,8,9]
def row0 : Block := ⟨(fun x => match x.val with | 0 => 14 | 1 => 13 | 2 => 11 | 3 => 12 | 4 => 10 | _ => 9),(fun x => match x.val with | 0 => 120 | 1 => 121 | 2 => 122 | _ => 123)⟩
def row1 : Block := ⟨(fun x => match x.val with | 0 => 24 | 1 => 23 | 2 => 21 | 3 => 22 | 4 => 20 | _ => 19),(fun x => match x.val with | 0 => 115 | 1 => 116 | 2 => 117 | _ => 118)⟩
def row2 : Block := ⟨(fun x => match x.val with | 0 => 30 | 1 => 29 | 2 => 27 | 3 => 28 | 4 => 26 | _ => 25),(fun x => match x.val with | 0 => 111 | 1 => 112 | 2 => 113 | _ => 114)⟩
def row3 : Block := ⟨(fun x => match x.val with | 0 => 44 | 1 => 43 | 2 => 41 | 3 => 42 | 4 => 40 | _ => 39),(fun x => match x.val with | 0 => 100 | 1 => 101 | 2 => 102 | _ => 103)⟩
def row4 : Block := ⟨(fun x => match x.val with | 0 => 50 | 1 => 49 | 2 => 47 | 3 => 48 | 4 => 46 | _ => 45),(fun x => match x.val with | 0 => 96 | 1 => 97 | 2 => 98 | _ => 99)⟩
def row5 : Block := ⟨(fun x => match x.val with | 0 => 60 | 1 => 59 | 2 => 57 | 3 => 58 | 4 => 56 | _ => 55),(fun x => match x.val with | 0 => 86 | 1 => 87 | 2 => 88 | _ => 89)⟩
def row6 : Block := ⟨(fun x => match x.val with | 0 => 79 | 1 => 78 | 2 => 76 | 3 => 77 | 4 => 75 | _ => 74),(fun x => match x.val with | 0 => 65 | 1 => 66 | 2 => 67 | _ => 68)⟩
def row7 : Block := ⟨(fun x => match x.val with | 0 => 85 | 1 => 84 | 2 => 82 | 3 => 83 | 4 => 81 | _ => 80),(fun x => match x.val with | 0 => 61 | 1 => 62 | 2 => 63 | _ => 64)⟩
def row8 : Block := ⟨(fun x => match x.val with | 0 => 95 | 1 => 94 | 2 => 92 | 3 => 93 | 4 => 91 | _ => 90),(fun x => match x.val with | 0 => 51 | 1 => 52 | 2 => 53 | _ => 54)⟩
def row9 : Block := ⟨(fun x => match x.val with | 0 => 110 | 1 => 109 | 2 => 107 | 3 => 108 | 4 => 106 | _ => 105),(fun x => match x.val with | 0 => 31 | 1 => 32 | 2 => 33 | _ => 34)⟩
def row : Row → Block
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 5 => row5
  | 6 => row6
  | 7 => row7
  | 8 => row8
  | 9 => row9
def rows := allRows.map row
def rowId (x : Pt) : Row := (if x.val < 63 then (if x.val < 31 then (if x.val < 15 then (if x.val < 7 then (if x.val < 3 then (if x.val < 1 then 0 else (if x.val < 2 then 0 else 0)) else (if x.val < 5 then (if x.val < 4 then 0 else 0) else (if x.val < 6 then 0 else 0))) else (if x.val < 11 then (if x.val < 9 then (if x.val < 8 then 0 else 0) else (if x.val < 10 then 0 else 0)) else (if x.val < 13 then (if x.val < 12 then 0 else 0) else (if x.val < 14 then 0 else 0)))) else (if x.val < 23 then (if x.val < 19 then (if x.val < 17 then (if x.val < 16 then 0 else 0) else (if x.val < 18 then 0 else 0)) else (if x.val < 21 then (if x.val < 20 then 1 else 1) else (if x.val < 22 then 1 else 1))) else (if x.val < 27 then (if x.val < 25 then (if x.val < 24 then 1 else 1) else (if x.val < 26 then 2 else 2)) else (if x.val < 29 then (if x.val < 28 then 2 else 2) else (if x.val < 30 then 2 else 2))))) else (if x.val < 47 then (if x.val < 39 then (if x.val < 35 then (if x.val < 33 then (if x.val < 32 then 0 else 0) else (if x.val < 34 then 0 else 0)) else (if x.val < 37 then (if x.val < 36 then 0 else 0) else (if x.val < 38 then 0 else 0))) else (if x.val < 43 then (if x.val < 41 then (if x.val < 40 then 3 else 3) else (if x.val < 42 then 3 else 3)) else (if x.val < 45 then (if x.val < 44 then 3 else 3) else (if x.val < 46 then 4 else 4)))) else (if x.val < 55 then (if x.val < 51 then (if x.val < 49 then (if x.val < 48 then 4 else 4) else (if x.val < 50 then 4 else 4)) else (if x.val < 53 then (if x.val < 52 then 0 else 0) else (if x.val < 54 then 0 else 0))) else (if x.val < 59 then (if x.val < 57 then (if x.val < 56 then 5 else 5) else (if x.val < 58 then 5 else 5)) else (if x.val < 61 then (if x.val < 60 then 5 else 5) else (if x.val < 62 then 0 else 0)))))) else (if x.val < 94 then (if x.val < 78 then (if x.val < 70 then (if x.val < 66 then (if x.val < 64 then 0 else (if x.val < 65 then 0 else 0)) else (if x.val < 68 then (if x.val < 67 then 0 else 0) else (if x.val < 69 then 0 else 0))) else (if x.val < 74 then (if x.val < 72 then (if x.val < 71 then 0 else 0) else (if x.val < 73 then 0 else 0)) else (if x.val < 76 then (if x.val < 75 then 6 else 6) else (if x.val < 77 then 6 else 6)))) else (if x.val < 86 then (if x.val < 82 then (if x.val < 80 then (if x.val < 79 then 6 else 6) else (if x.val < 81 then 7 else 7)) else (if x.val < 84 then (if x.val < 83 then 7 else 7) else (if x.val < 85 then 7 else 7))) else (if x.val < 90 then (if x.val < 88 then (if x.val < 87 then 0 else 0) else (if x.val < 89 then 0 else 0)) else (if x.val < 92 then (if x.val < 91 then 8 else 8) else (if x.val < 93 then 8 else 8))))) else (if x.val < 110 then (if x.val < 102 then (if x.val < 98 then (if x.val < 96 then (if x.val < 95 then 8 else 8) else (if x.val < 97 then 0 else 0)) else (if x.val < 100 then (if x.val < 99 then 0 else 0) else (if x.val < 101 then 0 else 0))) else (if x.val < 106 then (if x.val < 104 then (if x.val < 103 then 0 else 0) else (if x.val < 105 then 0 else 9)) else (if x.val < 108 then (if x.val < 107 then 9 else 9) else (if x.val < 109 then 9 else 9)))) else (if x.val < 118 then (if x.val < 114 then (if x.val < 112 then (if x.val < 111 then 9 else 0) else (if x.val < 113 then 0 else 0)) else (if x.val < 116 then (if x.val < 115 then 0 else 0) else (if x.val < 117 then 0 else 0))) else (if x.val < 122 then (if x.val < 120 then (if x.val < 119 then 0 else 0) else (if x.val < 121 then 0 else 0)) else (if x.val < 124 then (if x.val < 123 then 0 else 0) else (if x.val < 125 then 0 else 0)))))))
def lower : Idx → List Block
  | 0 => [⟨(fun x => match x.val with | 0 => 110 | 1 => 95 | 2 => 60 | 3 => 85 | 4 => 50 | _ => 30),(fun x => match x.val with | 0 => 9 | 1 => 19 | 2 => 39 | _ => 74)⟩,
    ⟨(fun x => match x.val with | 0 => 109 | 1 => 94 | 2 => 59 | 3 => 84 | 4 => 49 | _ => 29),(fun x => match x.val with | 0 => 10 | 1 => 20 | 2 => 40 | _ => 75)⟩,
    ⟨(fun x => match x.val with | 0 => 108 | 1 => 93 | 2 => 58 | 3 => 83 | 4 => 48 | _ => 28),(fun x => match x.val with | 0 => 11 | 1 => 21 | 2 => 41 | _ => 76)⟩,
    ⟨(fun x => match x.val with | 0 => 107 | 1 => 92 | 2 => 57 | 3 => 82 | 4 => 47 | _ => 27),(fun x => match x.val with | 0 => 12 | 1 => 22 | 2 => 42 | _ => 77)⟩,
    ⟨(fun x => match x.val with | 0 => 106 | 1 => 91 | 2 => 56 | 3 => 81 | 4 => 46 | _ => 26),(fun x => match x.val with | 0 => 13 | 1 => 23 | 2 => 43 | _ => 78)⟩,
    ⟨(fun x => match x.val with | 0 => 105 | 1 => 90 | 2 => 55 | 3 => 80 | 4 => 45 | _ => 25),(fun x => match x.val with | 0 => 14 | 1 => 24 | 2 => 44 | _ => 79)⟩]
  | 1 => [⟨(fun x => match x.val with | 0 => 110 | 1 => 95 | 2 => 60 | 3 => 79 | 4 => 44 | _ => 24),(fun x => match x.val with | 0 => 9 | 1 => 25 | 2 => 45 | _ => 80)⟩,
    ⟨(fun x => match x.val with | 0 => 109 | 1 => 94 | 2 => 59 | 3 => 78 | 4 => 43 | _ => 23),(fun x => match x.val with | 0 => 10 | 1 => 26 | 2 => 46 | _ => 81)⟩,
    ⟨(fun x => match x.val with | 0 => 108 | 1 => 93 | 2 => 58 | 3 => 77 | 4 => 42 | _ => 22),(fun x => match x.val with | 0 => 11 | 1 => 27 | 2 => 47 | _ => 82)⟩,
    ⟨(fun x => match x.val with | 0 => 107 | 1 => 92 | 2 => 57 | 3 => 76 | 4 => 41 | _ => 21),(fun x => match x.val with | 0 => 12 | 1 => 28 | 2 => 48 | _ => 83)⟩,
    ⟨(fun x => match x.val with | 0 => 106 | 1 => 91 | 2 => 56 | 3 => 75 | 4 => 40 | _ => 20),(fun x => match x.val with | 0 => 13 | 1 => 29 | 2 => 49 | _ => 84)⟩,
    ⟨(fun x => match x.val with | 0 => 105 | 1 => 90 | 2 => 55 | 3 => 74 | 4 => 39 | _ => 19),(fun x => match x.val with | 0 => 14 | 1 => 30 | 2 => 50 | _ => 85)⟩]
  | 2 => [⟨(fun x => match x.val with | 0 => 110 | 1 => 85 | 2 => 50 | 3 => 79 | 4 => 44 | _ => 14),(fun x => match x.val with | 0 => 19 | 1 => 25 | 2 => 55 | _ => 90)⟩,
    ⟨(fun x => match x.val with | 0 => 109 | 1 => 84 | 2 => 49 | 3 => 78 | 4 => 43 | _ => 13),(fun x => match x.val with | 0 => 20 | 1 => 26 | 2 => 56 | _ => 91)⟩,
    ⟨(fun x => match x.val with | 0 => 108 | 1 => 83 | 2 => 48 | 3 => 77 | 4 => 42 | _ => 12),(fun x => match x.val with | 0 => 21 | 1 => 27 | 2 => 57 | _ => 92)⟩,
    ⟨(fun x => match x.val with | 0 => 107 | 1 => 82 | 2 => 47 | 3 => 76 | 4 => 41 | _ => 11),(fun x => match x.val with | 0 => 22 | 1 => 28 | 2 => 58 | _ => 93)⟩,
    ⟨(fun x => match x.val with | 0 => 106 | 1 => 81 | 2 => 46 | 3 => 75 | 4 => 40 | _ => 10),(fun x => match x.val with | 0 => 23 | 1 => 29 | 2 => 59 | _ => 94)⟩,
    ⟨(fun x => match x.val with | 0 => 105 | 1 => 80 | 2 => 45 | 3 => 74 | 4 => 39 | _ => 9),(fun x => match x.val with | 0 => 24 | 1 => 30 | 2 => 60 | _ => 95)⟩]
  | 3 => [⟨(fun x => match x.val with | 0 => 95 | 1 => 85 | 2 => 30 | 3 => 79 | 4 => 24 | _ => 14),(fun x => match x.val with | 0 => 39 | 1 => 45 | 2 => 55 | _ => 105)⟩,
    ⟨(fun x => match x.val with | 0 => 94 | 1 => 84 | 2 => 29 | 3 => 78 | 4 => 23 | _ => 13),(fun x => match x.val with | 0 => 40 | 1 => 46 | 2 => 56 | _ => 106)⟩,
    ⟨(fun x => match x.val with | 0 => 93 | 1 => 83 | 2 => 28 | 3 => 77 | 4 => 22 | _ => 12),(fun x => match x.val with | 0 => 41 | 1 => 47 | 2 => 57 | _ => 107)⟩,
    ⟨(fun x => match x.val with | 0 => 92 | 1 => 82 | 2 => 27 | 3 => 76 | 4 => 21 | _ => 11),(fun x => match x.val with | 0 => 42 | 1 => 48 | 2 => 58 | _ => 108)⟩,
    ⟨(fun x => match x.val with | 0 => 91 | 1 => 81 | 2 => 26 | 3 => 75 | 4 => 20 | _ => 10),(fun x => match x.val with | 0 => 43 | 1 => 49 | 2 => 59 | _ => 109)⟩,
    ⟨(fun x => match x.val with | 0 => 90 | 1 => 80 | 2 => 25 | 3 => 74 | 4 => 19 | _ => 9),(fun x => match x.val with | 0 => 44 | 1 => 50 | 2 => 60 | _ => 110)⟩]
  | 4 => [⟨(fun x => match x.val with | 0 => 60 | 1 => 50 | 2 => 30 | 3 => 44 | 4 => 24 | _ => 14),(fun x => match x.val with | 0 => 74 | 1 => 80 | 2 => 90 | _ => 105)⟩,
    ⟨(fun x => match x.val with | 0 => 59 | 1 => 49 | 2 => 29 | 3 => 43 | 4 => 23 | _ => 13),(fun x => match x.val with | 0 => 75 | 1 => 81 | 2 => 91 | _ => 106)⟩,
    ⟨(fun x => match x.val with | 0 => 58 | 1 => 48 | 2 => 28 | 3 => 42 | 4 => 22 | _ => 12),(fun x => match x.val with | 0 => 76 | 1 => 82 | 2 => 92 | _ => 107)⟩,
    ⟨(fun x => match x.val with | 0 => 57 | 1 => 47 | 2 => 27 | 3 => 41 | 4 => 21 | _ => 11),(fun x => match x.val with | 0 => 77 | 1 => 83 | 2 => 93 | _ => 108)⟩,
    ⟨(fun x => match x.val with | 0 => 56 | 1 => 46 | 2 => 26 | 3 => 40 | 4 => 20 | _ => 10),(fun x => match x.val with | 0 => 78 | 1 => 84 | 2 => 94 | _ => 109)⟩,
    ⟨(fun x => match x.val with | 0 => 55 | 1 => 45 | 2 => 25 | 3 => 39 | 4 => 19 | _ => 9),(fun x => match x.val with | 0 => 79 | 1 => 85 | 2 => 95 | _ => 110)⟩]
def higher : Idx → List Block
  | 0 => [row6,row3,row1,row0]
  | 1 => [row7,row4,row2,row0]
  | 2 => [row8,row5,row2,row1]
  | 3 => [row9,row5,row4,row3]
  | 4 => [row9,row8,row7,row6]

end Prepub.K94.Packing
