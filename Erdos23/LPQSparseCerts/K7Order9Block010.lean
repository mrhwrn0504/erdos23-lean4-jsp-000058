module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0240 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 628,
  edges := [(0, 6), (1, 4), (2, 5), (2, 7), (2, 8), (3, 4), (3, 5), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 4), (1, 2), (1, 6), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0240_valid : lpqSparseCertificateCheck lpqK7Order9Cert0240 = true := by
  decide +kernel

def lpqK7Order9Cert0241 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 629,
  edges := [(0, 6), (1, 5), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0241_valid : lpqSparseCertificateCheck lpqK7Order9Cert0241 = true := by
  decide +kernel

def lpqK7Order9Cert0242 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 641,
  edges := [(0, 6), (1, 4), (1, 5), (2, 3), (2, 6), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6)],
  demands := [(3, 7), (3, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0242_valid : lpqSparseCertificateCheck lpqK7Order9Cert0242 = true := by
  decide +kernel

def lpqK7Order9Cert0243 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 642,
  edges := [(0, 6), (1, 5), (2, 4), (2, 6), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0243_valid : lpqSparseCertificateCheck lpqK7Order9Cert0243 = true := by
  decide +kernel

def lpqK7Order9Cert0244 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 649,
  edges := [(0, 6), (1, 4), (1, 7), (1, 8), (2, 3), (2, 6), (3, 5), (4, 5), (5, 6)],
  demands := [(0, 1), (1, 2), (3, 7), (3, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(193, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0244_valid : lpqSparseCertificateCheck lpqK7Order9Cert0244 = true := by
  decide +kernel

def lpqK7Order9Cert0245 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 650,
  edges := [(0, 6), (1, 5), (2, 4), (2, 7), (2, 8), (3, 4), (3, 6), (5, 7), (5, 8)],
  demands := [(0, 2), (0, 5), (1, 4), (1, 6), (3, 5), (6, 7), (6, 8)],
  weights := [25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(211, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0245_valid : lpqSparseCertificateCheck lpqK7Order9Cert0245 = true := by
  decide +kernel

def lpqK7Order9Cert0246 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 651,
  edges := [(0, 6), (1, 4), (2, 3), (2, 6), (3, 5), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 4), (1, 3), (1, 6), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0246_valid : lpqSparseCertificateCheck lpqK7Order9Cert0246 = true := by
  decide +kernel

def lpqK7Order9Cert0247 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 653,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5)],
  demands := [(0, 1), (0, 4), (2, 6), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(27, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0247_valid : lpqSparseCertificateCheck lpqK7Order9Cert0247 = true := by
  decide +kernel

def lpqK7Order9Cert0248 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 654,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (2, 4), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  demands := [(0, 1), (0, 3), (1, 2), (5, 6), (5, 7), (5, 8)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(21, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0248_valid : lpqSparseCertificateCheck lpqK7Order9Cert0248 = true := by
  decide +kernel

def lpqK7Order9Cert0249 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 655,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (2, 3), (2, 5), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0249_valid : lpqSparseCertificateCheck lpqK7Order9Cert0249 = true := by
  decide +kernel

def lpqK7Order9Cert0250 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 659,
  edges := [(0, 5), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0250_valid : lpqSparseCertificateCheck lpqK7Order9Cert0250 = true := by
  decide +kernel

def lpqK7Order9Cert0251 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 660,
  edges := [(0, 5), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 5), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0251_valid : lpqSparseCertificateCheck lpqK7Order9Cert0251 = true := by
  decide +kernel

def lpqK7Order9Cert0252 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 667,
  edges := [(0, 6), (1, 5), (2, 4), (2, 6), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 7), (5, 8)],
  demands := [(0, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0252_valid : lpqSparseCertificateCheck lpqK7Order9Cert0252 = true := by
  decide +kernel

def lpqK7Order9Cert0253 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 668,
  edges := [(0, 3), (1, 2), (1, 4), (1, 5), (2, 3), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 4), (0, 5), (3, 6), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0253_valid : lpqSparseCertificateCheck lpqK7Order9Cert0253 = true := by
  decide +kernel

def lpqK7Order9Cert0254 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 669,
  edges := [(0, 5), (1, 4), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0254_valid : lpqSparseCertificateCheck lpqK7Order9Cert0254 = true := by
  decide +kernel

def lpqK7Order9Cert0255 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 675,
  edges := [(0, 3), (1, 2), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0255_valid : lpqSparseCertificateCheck lpqK7Order9Cert0255 = true := by
  decide +kernel

def lpqK7Order9Cert0256 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 701,
  edges := [(0, 7), (0, 8), (1, 3), (2, 4), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6)],
  demands := [(0, 3), (0, 5), (0, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(61, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0256_valid : lpqSparseCertificateCheck lpqK7Order9Cert0256 = true := by
  decide +kernel

def lpqK7Order9Cert0257 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 703,
  edges := [(0, 1), (1, 2), (2, 5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0257_valid : lpqSparseCertificateCheck lpqK7Order9Cert0257 = true := by
  decide +kernel

def lpqK7Order9Cert0258 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 706,
  edges := [(0, 6), (1, 2), (1, 5), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 1), (2, 7), (2, 8)],
  weights := [25, 25, 25],
  dualCuts := [(27, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0258_valid : lpqSparseCertificateCheck lpqK7Order9Cert0258 = true := by
  decide +kernel

def lpqK7Order9Cert0259 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 707,
  edges := [(0, 7), (0, 8), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8)],
  demands := [(0, 1), (1, 2), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0259_valid : lpqSparseCertificateCheck lpqK7Order9Cert0259 = true := by
  decide +kernel

def lpqK7Order9Cert0260 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 708,
  edges := [(0, 7), (0, 8), (1, 4), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0260_valid : lpqSparseCertificateCheck lpqK7Order9Cert0260 = true := by
  decide +kernel

def lpqK7Order9Cert0261 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 714,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6)],
  demands := [(0, 2), (0, 5), (0, 6), (1, 5), (1, 6), (3, 4)],
  weights := [25, 49, 49, 25, 25, 25],
  dualCuts := [(52, ((25 : ℚ) / (1 : ℚ))), (247, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0261_valid : lpqSparseCertificateCheck lpqK7Order9Cert0261 = true := by
  decide +kernel

def lpqK7Order9Cert0262 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 717,
  edges := [(0, 4), (0, 7), (0, 8), (1, 3), (1, 7), (1, 8), (2, 3), (2, 4), (4, 5), (4, 6)],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0262_valid : lpqSparseCertificateCheck lpqK7Order9Cert0262 = true := by
  decide +kernel

def lpqK7Order9Cert0263 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 718,
  edges := [(0, 4), (0, 7), (0, 8), (1, 2), (1, 4), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0263_valid : lpqSparseCertificateCheck lpqK7Order9Cert0263 = true := by
  decide +kernel

end Erdos23
