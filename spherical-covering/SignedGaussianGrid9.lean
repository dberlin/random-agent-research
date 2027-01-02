module

public import SignedGaussianKernel

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedGaussianGrid9
open SignedGaussianKernel

def band : Band := ⟨242,45,180,200,152,1500,1280⟩

theorem valid : band.Valid := by constructor <;> decide

def weights : List ℕ := [
  26816596474, 26815239030, 26813841015, 26812402719, 26810924436, 26809399140,
  26807831246, 26806224119, 26804578039, 26802888996, 26801155044, 26799382881,
  26797572790, 26795722653, 26793826380, 26791892907, 26789922506, 26787913847,
  26785858929, 26783767792, 26781640714, 26779476036, 26777266066, 26775020848,
  26772740652, 26770422388, 26768060894, 26765665105, 26763235288, 26760765805,
  26758256245, 26755713332, 26753137322, 26750518924, 26747864696, 26745178037,
  26742457918, 26739694129, 26736898569, 26734071487, 26731206308, 26728303567,
  26725369950, 26722405708, 26719397608, 26716359145, 26713290695, 26710185195,
  26707043556, 26703872554, 26700670760, 26697427593, 26694155675, 26690855261,
  26687515598, 26684144385, 26680745283, 26677311851, 26673842942, 26670346738,
  26666820574, 26663255538, 26659663803, 26656045616, 26652386310, 26648700594,
  26644989008, 26641239338, 26637461166, 26633657704, 26629818641, 26625949519,
  26622055686, 26618128180, 26614169599, 26610186880, 26606171864, 26602125298,
  26598055156, 26593953551, 26589820450, 26585664336, 26581477041, 26577258844,
  26573018191, 26568746087, 26564444216, 26560120439, 26555764393, 26551380253,
  26546974752, 26542535614, 26538070595, 26533584757]

def base := 136
def last := 229
def floor (i : ℕ) : ℕ := weights[i-base]?.getD 0

private def accepted (i : ℕ) : Bool :=
  decide (floor i*(band.height*S) ≤ 1000000000000*band.total i i)

private theorem t136 : accepted 136 := by decide +kernel
private theorem t137 : accepted 137 := by decide +kernel
private theorem t138 : accepted 138 := by decide +kernel
private theorem t139 : accepted 139 := by decide +kernel
private theorem t140 : accepted 140 := by decide +kernel
private theorem t141 : accepted 141 := by decide +kernel
private theorem t142 : accepted 142 := by decide +kernel
private theorem t143 : accepted 143 := by decide +kernel
private theorem t144 : accepted 144 := by decide +kernel
private theorem t145 : accepted 145 := by decide +kernel
private theorem t146 : accepted 146 := by decide +kernel
private theorem t147 : accepted 147 := by decide +kernel
private theorem t148 : accepted 148 := by decide +kernel
private theorem t149 : accepted 149 := by decide +kernel
private theorem t150 : accepted 150 := by decide +kernel
private theorem t151 : accepted 151 := by decide +kernel
private theorem t152 : accepted 152 := by decide +kernel
private theorem t153 : accepted 153 := by decide +kernel
private theorem t154 : accepted 154 := by decide +kernel
private theorem t155 : accepted 155 := by decide +kernel
private theorem t156 : accepted 156 := by decide +kernel
private theorem t157 : accepted 157 := by decide +kernel
private theorem t158 : accepted 158 := by decide +kernel
private theorem t159 : accepted 159 := by decide +kernel
private theorem t160 : accepted 160 := by decide +kernel
private theorem t161 : accepted 161 := by decide +kernel
private theorem t162 : accepted 162 := by decide +kernel
private theorem t163 : accepted 163 := by decide +kernel
private theorem t164 : accepted 164 := by decide +kernel
private theorem t165 : accepted 165 := by decide +kernel
private theorem t166 : accepted 166 := by decide +kernel
private theorem t167 : accepted 167 := by decide +kernel
private theorem t168 : accepted 168 := by decide +kernel
private theorem t169 : accepted 169 := by decide +kernel
private theorem t170 : accepted 170 := by decide +kernel
private theorem t171 : accepted 171 := by decide +kernel
private theorem t172 : accepted 172 := by decide +kernel
private theorem t173 : accepted 173 := by decide +kernel
private theorem t174 : accepted 174 := by decide +kernel
private theorem t175 : accepted 175 := by decide +kernel
private theorem t176 : accepted 176 := by decide +kernel
private theorem t177 : accepted 177 := by decide +kernel
private theorem t178 : accepted 178 := by decide +kernel
private theorem t179 : accepted 179 := by decide +kernel
private theorem t180 : accepted 180 := by decide +kernel
private theorem t181 : accepted 181 := by decide +kernel
private theorem t182 : accepted 182 := by decide +kernel
private theorem t183 : accepted 183 := by decide +kernel
private theorem t184 : accepted 184 := by decide +kernel
private theorem t185 : accepted 185 := by decide +kernel
private theorem t186 : accepted 186 := by decide +kernel
private theorem t187 : accepted 187 := by decide +kernel
private theorem t188 : accepted 188 := by decide +kernel
private theorem t189 : accepted 189 := by decide +kernel
private theorem t190 : accepted 190 := by decide +kernel
private theorem t191 : accepted 191 := by decide +kernel
private theorem t192 : accepted 192 := by decide +kernel
private theorem t193 : accepted 193 := by decide +kernel
private theorem t194 : accepted 194 := by decide +kernel
private theorem t195 : accepted 195 := by decide +kernel
private theorem t196 : accepted 196 := by decide +kernel
private theorem t197 : accepted 197 := by decide +kernel
private theorem t198 : accepted 198 := by decide +kernel
private theorem t199 : accepted 199 := by decide +kernel
private theorem t200 : accepted 200 := by decide +kernel
private theorem t201 : accepted 201 := by decide +kernel
private theorem t202 : accepted 202 := by decide +kernel
private theorem t203 : accepted 203 := by decide +kernel
private theorem t204 : accepted 204 := by decide +kernel
private theorem t205 : accepted 205 := by decide +kernel
private theorem t206 : accepted 206 := by decide +kernel
private theorem t207 : accepted 207 := by decide +kernel
private theorem t208 : accepted 208 := by decide +kernel
private theorem t209 : accepted 209 := by decide +kernel
private theorem t210 : accepted 210 := by decide +kernel
private theorem t211 : accepted 211 := by decide +kernel
private theorem t212 : accepted 212 := by decide +kernel
private theorem t213 : accepted 213 := by decide +kernel
private theorem t214 : accepted 214 := by decide +kernel
private theorem t215 : accepted 215 := by decide +kernel
private theorem t216 : accepted 216 := by decide +kernel
private theorem t217 : accepted 217 := by decide +kernel
private theorem t218 : accepted 218 := by decide +kernel
private theorem t219 : accepted 219 := by decide +kernel
private theorem t220 : accepted 220 := by decide +kernel
private theorem t221 : accepted 221 := by decide +kernel
private theorem t222 : accepted 222 := by decide +kernel
private theorem t223 : accepted 223 := by decide +kernel
private theorem t224 : accepted 224 := by decide +kernel
private theorem t225 : accepted 225 := by decide +kernel
private theorem t226 : accepted 226 := by decide +kernel
private theorem t227 : accepted 227 := by decide +kernel
private theorem t228 : accepted 228 := by decide +kernel
private theorem t229 : accepted 229 := by decide +kernel

theorem checked {i : ℕ} (hl : 136 ≤ i) (hr : i ≤ 229) :
    floor i*(band.height*S) ≤ 1000000000000*band.total i i := by
  have h : accepted i := by
    interval_cases i
    · exact t136
    · exact t137
    · exact t138
    · exact t139
    · exact t140
    · exact t141
    · exact t142
    · exact t143
    · exact t144
    · exact t145
    · exact t146
    · exact t147
    · exact t148
    · exact t149
    · exact t150
    · exact t151
    · exact t152
    · exact t153
    · exact t154
    · exact t155
    · exact t156
    · exact t157
    · exact t158
    · exact t159
    · exact t160
    · exact t161
    · exact t162
    · exact t163
    · exact t164
    · exact t165
    · exact t166
    · exact t167
    · exact t168
    · exact t169
    · exact t170
    · exact t171
    · exact t172
    · exact t173
    · exact t174
    · exact t175
    · exact t176
    · exact t177
    · exact t178
    · exact t179
    · exact t180
    · exact t181
    · exact t182
    · exact t183
    · exact t184
    · exact t185
    · exact t186
    · exact t187
    · exact t188
    · exact t189
    · exact t190
    · exact t191
    · exact t192
    · exact t193
    · exact t194
    · exact t195
    · exact t196
    · exact t197
    · exact t198
    · exact t199
    · exact t200
    · exact t201
    · exact t202
    · exact t203
    · exact t204
    · exact t205
    · exact t206
    · exact t207
    · exact t208
    · exact t209
    · exact t210
    · exact t211
    · exact t212
    · exact t213
    · exact t214
    · exact t215
    · exact t216
    · exact t217
    · exact t218
    · exact t219
    · exact t220
    · exact t221
    · exact t222
    · exact t223
    · exact t224
    · exact t225
    · exact t226
    · exact t227
    · exact t228
    · exact t229
  exact of_decide_eq_true h

theorem lower {i : ℕ} (hl : 136 ≤ i) (hr : i ≤ 229) :
    (floor i:ℝ)/1000000000000 ≤ Band.sum valid i :=
  Band.certified valid le_rfl le_rfl (checked hl hr)

end SphericalCovering.SignedGaussianGrid9
