module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3288 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9675,
  edges := [(0, 5), (0, 6), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 3), (0, 4), (2, 4), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3288_valid : lpqSparseCertificateCheck lpqOrder10Cert3288 = true := by
  decide +kernel

def lpqOrder10Cert3289 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9676,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (2, 4), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3289_valid : lpqSparseCertificateCheck lpqOrder10Cert3289 = true := by
  decide +kernel

def lpqOrder10Cert3290 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9677,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 1), (0, 4), (2, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(365, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3290_valid : lpqSparseCertificateCheck lpqOrder10Cert3290 = true := by
  decide +kernel

def lpqOrder10Cert3291 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9678,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3291_valid : lpqSparseCertificateCheck lpqOrder10Cert3291 = true := by
  decide +kernel

def lpqOrder10Cert3292 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9679,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3292_valid : lpqSparseCertificateCheck lpqOrder10Cert3292 = true := by
  decide +kernel

def lpqOrder10Cert3293 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9680,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (1, 2), (1, 4), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(430, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3293_valid : lpqSparseCertificateCheck lpqOrder10Cert3293 = true := by
  decide +kernel

def lpqOrder10Cert3294 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9681,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 2), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3294_valid : lpqSparseCertificateCheck lpqOrder10Cert3294 = true := by
  decide +kernel

def lpqOrder10Cert3295 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9682,
  edges := [(0, 5), (0, 6), (1, 5), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(461, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3295_valid : lpqSparseCertificateCheck lpqOrder10Cert3295 = true := by
  decide +kernel

def lpqOrder10Cert3296 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9683,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3296_valid : lpqSparseCertificateCheck lpqOrder10Cert3296 = true := by
  decide +kernel

def lpqOrder10Cert3297 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9697,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 5), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(167, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3297_valid : lpqSparseCertificateCheck lpqOrder10Cert3297 = true := by
  decide +kernel

def lpqOrder10Cert3298 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9700,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(69, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3298_valid : lpqSparseCertificateCheck lpqOrder10Cert3298 = true := by
  decide +kernel

def lpqOrder10Cert3299 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9701,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3299_valid : lpqSparseCertificateCheck lpqOrder10Cert3299 = true := by
  decide +kernel

def lpqOrder10Cert3300 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9705,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 4), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3300_valid : lpqSparseCertificateCheck lpqOrder10Cert3300 = true := by
  decide +kernel

def lpqOrder10Cert3301 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9706,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3301_valid : lpqSparseCertificateCheck lpqOrder10Cert3301 = true := by
  decide +kernel

def lpqOrder10Cert3302 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9707,
  edges := [(0, 5), (0, 6), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3302_valid : lpqSparseCertificateCheck lpqOrder10Cert3302 = true := by
  decide +kernel

def lpqOrder10Cert3303 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9708,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3303_valid : lpqSparseCertificateCheck lpqOrder10Cert3303 = true := by
  decide +kernel

def lpqOrder10Cert3304 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9712,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3304_valid : lpqSparseCertificateCheck lpqOrder10Cert3304 = true := by
  decide +kernel

def lpqOrder10Cert3305 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9738,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (5, 8)],
  demands := [(0, 5), (1, 4), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (220, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3305_valid : lpqSparseCertificateCheck lpqOrder10Cert3305 = true := by
  decide +kernel

def lpqOrder10Cert3306 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9740,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [(2, 3), (2, 4), (5, 6), (5, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (34, ((25 : ℚ) / (2 : ℚ))), (204, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3306_valid : lpqSparseCertificateCheck lpqOrder10Cert3306 = true := by
  decide +kernel

def lpqOrder10Cert3307 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9741,
  edges := [(0, 5), (0, 6), (1, 5), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (7, 9)],
  demands := [(0, 7), (2, 8), (3, 6), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(204, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3307_valid : lpqSparseCertificateCheck lpqOrder10Cert3307 = true := by
  decide +kernel

def lpqOrder10Cert3308 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9742,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3308_valid : lpqSparseCertificateCheck lpqOrder10Cert3308 = true := by
  decide +kernel

def lpqOrder10Cert3309 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9744,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3309_valid : lpqSparseCertificateCheck lpqOrder10Cert3309 = true := by
  decide +kernel

def lpqOrder10Cert3310 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9745,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (2, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3310_valid : lpqSparseCertificateCheck lpqOrder10Cert3310 = true := by
  decide +kernel

def lpqOrder10Cert3311 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9746,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3311_valid : lpqSparseCertificateCheck lpqOrder10Cert3311 = true := by
  decide +kernel

end Erdos23
