module

public import SignedGaussianKernel

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedGaussianGrid7
open SignedGaussianKernel

def band : Band := ⟨255,46,178,200,152,1500,1280⟩

theorem valid : band.Valid := by constructor <;> decide

def weights : List ℕ := [
  23928141593, 23927507136, 23926842958, 23926147761, 23925412131, 23924647358,
  23923853661, 23923018928, 23922155083, 23921262886, 23920331634, 23919370221,
  23918381021, 23917354298, 23916296802, 23915212075, 23914090910, 23912938794,
  23911760002, 23910545401, 23909300114, 23908028697, 23906721649, 23905384622,
  23904022003, 23902623480, 23901196121, 23899743710, 23898254660, 23896738369,
  23895197552, 23893618912, 23892015067, 23890386243, 23888719907, 23887029868,
  23885312961, 23883561262, 23881786380, 23879982279, 23878146555, 23876288160,
  23874397739, 23872479312, 23870538723, 23868562839, 23866563015, 23864539587,
  23862481031, 23860401106, 23858293599, 23856155726, 23853996979, 23851806213,
  23849590290, 23847353384, 23845080765, 23842788051, 23840469206, 23838120557,
  23835752300, 23833352293, 23830928849, 23828484046, 23826005879, 23823508863,
  23820984160, 23818433159, 23815863791, 23813259925, 23810637296, 23807989918,
  23805314479, 23802621416, 23799896079, 23797150920, 23794382837, 23791586021,
  23788772321, 23785927443, 23783062788, 23780175910, 23777260731, 23774329396,
  23771366856, 23768385687, 23765381871, 23762351290, 23759305277, 23756226898,
  23753132149, 23750013199, 23746870133, 23743710878, 23740519903, 23737314465,
  23734082133, 23730829451, 23727557492, 23724257970, 23720944693, 23717600679,
  23714241211, 23710858232, 23707452972, 23704031276, 23700580620, 23697117158,
  23693624792]

def base := 219
def last := 327
def floor (i : ℕ) : ℕ := weights[i-base]?.getD 0

private def accepted (i : ℕ) : Bool :=
  decide (floor i*(band.height*S) ≤ 1000000000000*band.total i i)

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
private theorem t230 : accepted 230 := by decide +kernel
private theorem t231 : accepted 231 := by decide +kernel
private theorem t232 : accepted 232 := by decide +kernel
private theorem t233 : accepted 233 := by decide +kernel
private theorem t234 : accepted 234 := by decide +kernel
private theorem t235 : accepted 235 := by decide +kernel
private theorem t236 : accepted 236 := by decide +kernel
private theorem t237 : accepted 237 := by decide +kernel
private theorem t238 : accepted 238 := by decide +kernel
private theorem t239 : accepted 239 := by decide +kernel
private theorem t240 : accepted 240 := by decide +kernel
private theorem t241 : accepted 241 := by decide +kernel
private theorem t242 : accepted 242 := by decide +kernel
private theorem t243 : accepted 243 := by decide +kernel
private theorem t244 : accepted 244 := by decide +kernel
private theorem t245 : accepted 245 := by decide +kernel
private theorem t246 : accepted 246 := by decide +kernel
private theorem t247 : accepted 247 := by decide +kernel
private theorem t248 : accepted 248 := by decide +kernel
private theorem t249 : accepted 249 := by decide +kernel
private theorem t250 : accepted 250 := by decide +kernel
private theorem t251 : accepted 251 := by decide +kernel
private theorem t252 : accepted 252 := by decide +kernel
private theorem t253 : accepted 253 := by decide +kernel
private theorem t254 : accepted 254 := by decide +kernel
private theorem t255 : accepted 255 := by decide +kernel
private theorem t256 : accepted 256 := by decide +kernel
private theorem t257 : accepted 257 := by decide +kernel
private theorem t258 : accepted 258 := by decide +kernel
private theorem t259 : accepted 259 := by decide +kernel
private theorem t260 : accepted 260 := by decide +kernel
private theorem t261 : accepted 261 := by decide +kernel
private theorem t262 : accepted 262 := by decide +kernel
private theorem t263 : accepted 263 := by decide +kernel
private theorem t264 : accepted 264 := by decide +kernel
private theorem t265 : accepted 265 := by decide +kernel
private theorem t266 : accepted 266 := by decide +kernel
private theorem t267 : accepted 267 := by decide +kernel
private theorem t268 : accepted 268 := by decide +kernel
private theorem t269 : accepted 269 := by decide +kernel
private theorem t270 : accepted 270 := by decide +kernel
private theorem t271 : accepted 271 := by decide +kernel
private theorem t272 : accepted 272 := by decide +kernel
private theorem t273 : accepted 273 := by decide +kernel
private theorem t274 : accepted 274 := by decide +kernel
private theorem t275 : accepted 275 := by decide +kernel
private theorem t276 : accepted 276 := by decide +kernel
private theorem t277 : accepted 277 := by decide +kernel
private theorem t278 : accepted 278 := by decide +kernel
private theorem t279 : accepted 279 := by decide +kernel
private theorem t280 : accepted 280 := by decide +kernel
private theorem t281 : accepted 281 := by decide +kernel
private theorem t282 : accepted 282 := by decide +kernel
private theorem t283 : accepted 283 := by decide +kernel
private theorem t284 : accepted 284 := by decide +kernel
private theorem t285 : accepted 285 := by decide +kernel
private theorem t286 : accepted 286 := by decide +kernel
private theorem t287 : accepted 287 := by decide +kernel
private theorem t288 : accepted 288 := by decide +kernel
private theorem t289 : accepted 289 := by decide +kernel
private theorem t290 : accepted 290 := by decide +kernel
private theorem t291 : accepted 291 := by decide +kernel
private theorem t292 : accepted 292 := by decide +kernel
private theorem t293 : accepted 293 := by decide +kernel
private theorem t294 : accepted 294 := by decide +kernel
private theorem t295 : accepted 295 := by decide +kernel
private theorem t296 : accepted 296 := by decide +kernel
private theorem t297 : accepted 297 := by decide +kernel
private theorem t298 : accepted 298 := by decide +kernel
private theorem t299 : accepted 299 := by decide +kernel
private theorem t300 : accepted 300 := by decide +kernel
private theorem t301 : accepted 301 := by decide +kernel
private theorem t302 : accepted 302 := by decide +kernel
private theorem t303 : accepted 303 := by decide +kernel
private theorem t304 : accepted 304 := by decide +kernel
private theorem t305 : accepted 305 := by decide +kernel
private theorem t306 : accepted 306 := by decide +kernel
private theorem t307 : accepted 307 := by decide +kernel
private theorem t308 : accepted 308 := by decide +kernel
private theorem t309 : accepted 309 := by decide +kernel
private theorem t310 : accepted 310 := by decide +kernel
private theorem t311 : accepted 311 := by decide +kernel
private theorem t312 : accepted 312 := by decide +kernel
private theorem t313 : accepted 313 := by decide +kernel
private theorem t314 : accepted 314 := by decide +kernel
private theorem t315 : accepted 315 := by decide +kernel
private theorem t316 : accepted 316 := by decide +kernel
private theorem t317 : accepted 317 := by decide +kernel
private theorem t318 : accepted 318 := by decide +kernel
private theorem t319 : accepted 319 := by decide +kernel
private theorem t320 : accepted 320 := by decide +kernel
private theorem t321 : accepted 321 := by decide +kernel
private theorem t322 : accepted 322 := by decide +kernel
private theorem t323 : accepted 323 := by decide +kernel
private theorem t324 : accepted 324 := by decide +kernel
private theorem t325 : accepted 325 := by decide +kernel
private theorem t326 : accepted 326 := by decide +kernel
private theorem t327 : accepted 327 := by decide +kernel

theorem checked {i : ℕ} (hl : 219 ≤ i) (hr : i ≤ 327) :
    floor i*(band.height*S) ≤ 1000000000000*band.total i i := by
  have h : accepted i := by
    interval_cases i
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
    · exact t230
    · exact t231
    · exact t232
    · exact t233
    · exact t234
    · exact t235
    · exact t236
    · exact t237
    · exact t238
    · exact t239
    · exact t240
    · exact t241
    · exact t242
    · exact t243
    · exact t244
    · exact t245
    · exact t246
    · exact t247
    · exact t248
    · exact t249
    · exact t250
    · exact t251
    · exact t252
    · exact t253
    · exact t254
    · exact t255
    · exact t256
    · exact t257
    · exact t258
    · exact t259
    · exact t260
    · exact t261
    · exact t262
    · exact t263
    · exact t264
    · exact t265
    · exact t266
    · exact t267
    · exact t268
    · exact t269
    · exact t270
    · exact t271
    · exact t272
    · exact t273
    · exact t274
    · exact t275
    · exact t276
    · exact t277
    · exact t278
    · exact t279
    · exact t280
    · exact t281
    · exact t282
    · exact t283
    · exact t284
    · exact t285
    · exact t286
    · exact t287
    · exact t288
    · exact t289
    · exact t290
    · exact t291
    · exact t292
    · exact t293
    · exact t294
    · exact t295
    · exact t296
    · exact t297
    · exact t298
    · exact t299
    · exact t300
    · exact t301
    · exact t302
    · exact t303
    · exact t304
    · exact t305
    · exact t306
    · exact t307
    · exact t308
    · exact t309
    · exact t310
    · exact t311
    · exact t312
    · exact t313
    · exact t314
    · exact t315
    · exact t316
    · exact t317
    · exact t318
    · exact t319
    · exact t320
    · exact t321
    · exact t322
    · exact t323
    · exact t324
    · exact t325
    · exact t326
    · exact t327
  exact of_decide_eq_true h

theorem lower {i : ℕ} (hl : 219 ≤ i) (hr : i ≤ 327) :
    (floor i:ℝ)/1000000000000 ≤ Band.sum valid i :=
  Band.certified valid le_rfl le_rfl (checked hl hr)

end SphericalCovering.SignedGaussianGrid7
