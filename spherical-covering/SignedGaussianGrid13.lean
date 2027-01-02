module

public import SignedGaussianKernel

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedGaussianGrid13
open SignedGaussianKernel

def band : Band := ⟨233,45,184,200,152,1500,1280⟩

theorem valid : band.Valid := by constructor <;> decide

def weights : List ℕ := [
  29063639783, 29061996773, 29060301923, 29058559133, 29056768745, 29054931101,
  29053046541, 29051110784, 29049124810, 29047092817, 29045015134, 29042892094,
  29040724029, 29038503127, 29036236806, 29033926323, 29031571997, 29029174153,
  29026727899, 29024234325, 29021698073, 29019119461, 29016498801, 29013831971,
  29011118021, 29008362843, 29005566745, 29002730036, 28999847241, 28996919612,
  28993952167, 28990945209, 28987899038, 28984804716, 28981669931, 28978496708,
  28975285345, 28972032766, 28968734558, 28965398973, 28962026297, 28958616820,
  28955160262, 28951666127, 28948135938, 28944569978, 28940960939, 28937311995,
  28933628013, 28929909269, 28926150183, 28922350101, 28918515972, 28914648078,
  28910741301, 28906793677, 28902812985, 28898799498, 28894747330, 28890655690,
  28886531944, 28882376363]

def base := 80
def last := 141
def floor (i : ℕ) : ℕ := weights[i-base]?.getD 0

private def accepted (i : ℕ) : Bool :=
  decide (floor i*(band.height*S) ≤ 1000000000000*band.total i i)

private theorem t80 : accepted 80 := by decide +kernel
private theorem t81 : accepted 81 := by decide +kernel
private theorem t82 : accepted 82 := by decide +kernel
private theorem t83 : accepted 83 := by decide +kernel
private theorem t84 : accepted 84 := by decide +kernel
private theorem t85 : accepted 85 := by decide +kernel
private theorem t86 : accepted 86 := by decide +kernel
private theorem t87 : accepted 87 := by decide +kernel
private theorem t88 : accepted 88 := by decide +kernel
private theorem t89 : accepted 89 := by decide +kernel
private theorem t90 : accepted 90 := by decide +kernel
private theorem t91 : accepted 91 := by decide +kernel
private theorem t92 : accepted 92 := by decide +kernel
private theorem t93 : accepted 93 := by decide +kernel
private theorem t94 : accepted 94 := by decide +kernel
private theorem t95 : accepted 95 := by decide +kernel
private theorem t96 : accepted 96 := by decide +kernel
private theorem t97 : accepted 97 := by decide +kernel
private theorem t98 : accepted 98 := by decide +kernel
private theorem t99 : accepted 99 := by decide +kernel
private theorem t100 : accepted 100 := by decide +kernel
private theorem t101 : accepted 101 := by decide +kernel
private theorem t102 : accepted 102 := by decide +kernel
private theorem t103 : accepted 103 := by decide +kernel
private theorem t104 : accepted 104 := by decide +kernel
private theorem t105 : accepted 105 := by decide +kernel
private theorem t106 : accepted 106 := by decide +kernel
private theorem t107 : accepted 107 := by decide +kernel
private theorem t108 : accepted 108 := by decide +kernel
private theorem t109 : accepted 109 := by decide +kernel
private theorem t110 : accepted 110 := by decide +kernel
private theorem t111 : accepted 111 := by decide +kernel
private theorem t112 : accepted 112 := by decide +kernel
private theorem t113 : accepted 113 := by decide +kernel
private theorem t114 : accepted 114 := by decide +kernel
private theorem t115 : accepted 115 := by decide +kernel
private theorem t116 : accepted 116 := by decide +kernel
private theorem t117 : accepted 117 := by decide +kernel
private theorem t118 : accepted 118 := by decide +kernel
private theorem t119 : accepted 119 := by decide +kernel
private theorem t120 : accepted 120 := by decide +kernel
private theorem t121 : accepted 121 := by decide +kernel
private theorem t122 : accepted 122 := by decide +kernel
private theorem t123 : accepted 123 := by decide +kernel
private theorem t124 : accepted 124 := by decide +kernel
private theorem t125 : accepted 125 := by decide +kernel
private theorem t126 : accepted 126 := by decide +kernel
private theorem t127 : accepted 127 := by decide +kernel
private theorem t128 : accepted 128 := by decide +kernel
private theorem t129 : accepted 129 := by decide +kernel
private theorem t130 : accepted 130 := by decide +kernel
private theorem t131 : accepted 131 := by decide +kernel
private theorem t132 : accepted 132 := by decide +kernel
private theorem t133 : accepted 133 := by decide +kernel
private theorem t134 : accepted 134 := by decide +kernel
private theorem t135 : accepted 135 := by decide +kernel
private theorem t136 : accepted 136 := by decide +kernel
private theorem t137 : accepted 137 := by decide +kernel
private theorem t138 : accepted 138 := by decide +kernel
private theorem t139 : accepted 139 := by decide +kernel
private theorem t140 : accepted 140 := by decide +kernel
private theorem t141 : accepted 141 := by decide +kernel

theorem checked {i : ℕ} (hl : 80 ≤ i) (hr : i ≤ 141) :
    floor i*(band.height*S) ≤ 1000000000000*band.total i i := by
  have h : accepted i := by
    interval_cases i
    · exact t80
    · exact t81
    · exact t82
    · exact t83
    · exact t84
    · exact t85
    · exact t86
    · exact t87
    · exact t88
    · exact t89
    · exact t90
    · exact t91
    · exact t92
    · exact t93
    · exact t94
    · exact t95
    · exact t96
    · exact t97
    · exact t98
    · exact t99
    · exact t100
    · exact t101
    · exact t102
    · exact t103
    · exact t104
    · exact t105
    · exact t106
    · exact t107
    · exact t108
    · exact t109
    · exact t110
    · exact t111
    · exact t112
    · exact t113
    · exact t114
    · exact t115
    · exact t116
    · exact t117
    · exact t118
    · exact t119
    · exact t120
    · exact t121
    · exact t122
    · exact t123
    · exact t124
    · exact t125
    · exact t126
    · exact t127
    · exact t128
    · exact t129
    · exact t130
    · exact t131
    · exact t132
    · exact t133
    · exact t134
    · exact t135
    · exact t136
    · exact t137
    · exact t138
    · exact t139
    · exact t140
    · exact t141
  exact of_decide_eq_true h

theorem lower {i : ℕ} (hl : 80 ≤ i) (hr : i ≤ 141) :
    (floor i:ℝ)/1000000000000 ≤ Band.sum valid i :=
  Band.certified valid le_rfl le_rfl (checked hl hr)

end SphericalCovering.SignedGaussianGrid13
