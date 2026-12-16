module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3312 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9752,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3312_valid : lpqSparseCertificateCheck lpqOrder10Cert3312 = true := by
  decide +kernel

def lpqOrder10Cert3313 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9753,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 7)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(88, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3313_valid : lpqSparseCertificateCheck lpqOrder10Cert3313 = true := by
  decide +kernel

def lpqOrder10Cert3314 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9759,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8)],
  demands := [(3, 8), (4, 7), (4, 9)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3314_valid : lpqSparseCertificateCheck lpqOrder10Cert3314 = true := by
  decide +kernel

def lpqOrder10Cert3315 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9760,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3315_valid : lpqSparseCertificateCheck lpqOrder10Cert3315 = true := by
  decide +kernel

def lpqOrder10Cert3316 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9761,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3316_valid : lpqSparseCertificateCheck lpqOrder10Cert3316 = true := by
  decide +kernel

def lpqOrder10Cert3317 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9762,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3317_valid : lpqSparseCertificateCheck lpqOrder10Cert3317 = true := by
  decide +kernel

def lpqOrder10Cert3318 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9763,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3318_valid : lpqSparseCertificateCheck lpqOrder10Cert3318 = true := by
  decide +kernel

def lpqOrder10Cert3319 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9764,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(7, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3319_valid : lpqSparseCertificateCheck lpqOrder10Cert3319 = true := by
  decide +kernel

def lpqOrder10Cert3320 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9766,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3320_valid : lpqSparseCertificateCheck lpqOrder10Cert3320 = true := by
  decide +kernel

def lpqOrder10Cert3321 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9767,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3321_valid : lpqSparseCertificateCheck lpqOrder10Cert3321 = true := by
  decide +kernel

def lpqOrder10Cert3322 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9768,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3322_valid : lpqSparseCertificateCheck lpqOrder10Cert3322 = true := by
  decide +kernel

def lpqOrder10Cert3323 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9769,
  edges := [(0, 4), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(3, 9), (4, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3323_valid : lpqSparseCertificateCheck lpqOrder10Cert3323 = true := by
  decide +kernel

def lpqOrder10Cert3324 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9770,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3324_valid : lpqSparseCertificateCheck lpqOrder10Cert3324 = true := by
  decide +kernel

def lpqOrder10Cert3325 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9771,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3325_valid : lpqSparseCertificateCheck lpqOrder10Cert3325 = true := by
  decide +kernel

def lpqOrder10Cert3326 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9772,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3326_valid : lpqSparseCertificateCheck lpqOrder10Cert3326 = true := by
  decide +kernel

def lpqOrder10Cert3327 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9773,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3327_valid : lpqSparseCertificateCheck lpqOrder10Cert3327 = true := by
  decide +kernel

def lpqOrder10Cert3328 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9779,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3328_valid : lpqSparseCertificateCheck lpqOrder10Cert3328 = true := by
  decide +kernel

def lpqOrder10Cert3329 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9780,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3329_valid : lpqSparseCertificateCheck lpqOrder10Cert3329 = true := by
  decide +kernel

def lpqOrder10Cert3330 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9781,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3330_valid : lpqSparseCertificateCheck lpqOrder10Cert3330 = true := by
  decide +kernel

def lpqOrder10Cert3331 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9782,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3331_valid : lpqSparseCertificateCheck lpqOrder10Cert3331 = true := by
  decide +kernel

def lpqOrder10Cert3332 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9784,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3332_valid : lpqSparseCertificateCheck lpqOrder10Cert3332 = true := by
  decide +kernel

def lpqOrder10Cert3333 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9785,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 2), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3333_valid : lpqSparseCertificateCheck lpqOrder10Cert3333 = true := by
  decide +kernel

def lpqOrder10Cert3334 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9786,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3334_valid : lpqSparseCertificateCheck lpqOrder10Cert3334 = true := by
  decide +kernel

def lpqOrder10Cert3335 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9787,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(6, 7), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3335_valid : lpqSparseCertificateCheck lpqOrder10Cert3335 = true := by
  decide +kernel

end Erdos23
