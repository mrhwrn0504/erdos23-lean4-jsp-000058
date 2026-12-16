module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0264 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 725,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (3, 8), (4, 5), (4, 7), (6, 8)],
  demands := [(0, 1), (0, 4), (1, 3), (1, 6), (2, 5), (2, 7), (4, 6), (7, 8)],
  weights := [49, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(89, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0264_valid : lpqSparseCertificateCheck lpqK7Order9Cert0264 = true := by
  decide +kernel

def lpqK7Order9Cert0265 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 726,
  edges := [(0, 8), (1, 6), (2, 5), (3, 4), (3, 8), (4, 7), (5, 8), (6, 7), (7, 8)],
  demands := [(0, 1), (1, 3), (1, 5), (2, 4), (2, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(3, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0265_valid : lpqSparseCertificateCheck lpqK7Order9Cert0265 = true := by
  decide +kernel

def lpqK7Order9Cert0266 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 728,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 8), (4, 5), (4, 6), (7, 8)],
  demands := [(0, 4), (1, 5), (1, 6), (4, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(56, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0266_valid : lpqSparseCertificateCheck lpqK7Order9Cert0266 = true := by
  decide +kernel

def lpqK7Order9Cert0267 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 730,
  edges := [(0, 8), (1, 6), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 7), (6, 8), (7, 8)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0267_valid : lpqSparseCertificateCheck lpqK7Order9Cert0267 = true := by
  decide +kernel

def lpqK7Order9Cert0268 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 732,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (4, 6), (4, 8), (5, 7), (7, 8)],
  demands := [(0, 2), (0, 3), (1, 6), (2, 3), (2, 7), (3, 4), (5, 6)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (42, ((1 : ℚ) / (2 : ℚ))), (85, ((49 : ℚ) / (2 : ℚ))), (255, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0268_valid : lpqSparseCertificateCheck lpqK7Order9Cert0268 = true := by
  decide +kernel

def lpqK7Order9Cert0269 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 737,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (4, 6), (4, 7), (5, 8), (6, 8), (7, 8)],
  demands := [(1, 2), (1, 3), (2, 3), (3, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0269_valid : lpqSparseCertificateCheck lpqK7Order9Cert0269 = true := by
  decide +kernel

def lpqK7Order9Cert0270 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 740,
  edges := [(0, 8), (1, 7), (2, 6), (3, 4), (3, 8), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (1, 3), (2, 4)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0270_valid : lpqSparseCertificateCheck lpqK7Order9Cert0270 = true := by
  decide +kernel

def lpqK7Order9Cert0271 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 741,
  edges := [(0, 8), (1, 7), (2, 4), (3, 6), (3, 8), (4, 5), (5, 6), (5, 8), (6, 7), (7, 8)],
  demands := [(0, 2), (1, 4), (2, 3), (2, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0271_valid : lpqSparseCertificateCheck lpqK7Order9Cert0271 = true := by
  decide +kernel

def lpqK7Order9Cert0272 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 742,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 8), (4, 5), (4, 6), (6, 7), (7, 8)],
  demands := [(0, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0272_valid : lpqSparseCertificateCheck lpqK7Order9Cert0272 = true := by
  decide +kernel

def lpqK7Order9Cert0273 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 743,
  edges := [(0, 8), (1, 5), (2, 7), (2, 8), (3, 4), (3, 8), (4, 6), (5, 7), (6, 7), (6, 8)],
  demands := [(0, 5), (1, 4), (1, 8), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0273_valid : lpqSparseCertificateCheck lpqK7Order9Cert0273 = true := by
  decide +kernel

def lpqK7Order9Cert0274 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 744,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 4), (3, 8), (4, 5), (5, 6), (5, 8), (6, 7), (7, 8)],
  demands := [(1, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0274_valid : lpqSparseCertificateCheck lpqK7Order9Cert0274 = true := by
  decide +kernel

def lpqK7Order9Cert0275 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 757,
  edges := [(0, 8), (1, 7), (2, 6), (3, 7), (3, 8), (4, 5), (4, 8), (5, 6), (6, 7)],
  demands := [(0, 1), (0, 6), (1, 4), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0275_valid : lpqSparseCertificateCheck lpqK7Order9Cert0275 = true := by
  decide +kernel

def lpqK7Order9Cert0276 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 764,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 2), (1, 3), (2, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0276_valid : lpqSparseCertificateCheck lpqK7Order9Cert0276 = true := by
  decide +kernel

def lpqK7Order9Cert0277 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 765,
  edges := [(0, 8), (1, 5), (2, 7), (2, 8), (3, 4), (3, 7), (4, 6), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 3), (1, 4), (1, 7), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0277_valid : lpqSparseCertificateCheck lpqK7Order9Cert0277 = true := by
  decide +kernel

def lpqK7Order9Cert0278 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 767,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 2), (2, 3)],
  weights := [25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0278_valid : lpqSparseCertificateCheck lpqK7Order9Cert0278 = true := by
  decide +kernel

def lpqK7Order9Cert0279 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 769,
  edges := [(0, 6), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6)],
  demands := [(0, 4), (1, 2), (1, 7), (1, 8), (2, 6), (4, 5)],
  weights := [25, 49, 25, 25, 25, 25],
  dualCuts := [(206, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0279_valid : lpqSparseCertificateCheck lpqK7Order9Cert0279 = true := by
  decide +kernel

def lpqK7Order9Cert0280 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 772,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (2, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0280_valid : lpqSparseCertificateCheck lpqK7Order9Cert0280 = true := by
  decide +kernel

def lpqK7Order9Cert0281 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 773,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0281_valid : lpqSparseCertificateCheck lpqK7Order9Cert0281 = true := by
  decide +kernel

def lpqK7Order9Cert0282 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 780,
  edges := [(0, 7), (1, 6), (2, 5), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8)],
  demands := [(0, 1), (0, 4), (0, 5), (1, 3), (1, 5), (2, 6), (2, 7), (6, 7)],
  weights := [49, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(18, ((1 : ℚ) / (2 : ℚ))), (41, ((49 : ℚ) / (2 : ℚ))), (187, ((1 : ℚ) / (2 : ℚ))), (191, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0282_valid : lpqSparseCertificateCheck lpqK7Order9Cert0282 = true := by
  decide +kernel

def lpqK7Order9Cert0283 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 782,
  edges := [(0, 7), (0, 8), (1, 5), (2, 4), (3, 5), (3, 6), (4, 6), (6, 7), (6, 8)],
  demands := [(0, 2), (0, 5), (1, 4), (1, 7), (1, 8), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0283_valid : lpqSparseCertificateCheck lpqK7Order9Cert0283 = true := by
  decide +kernel

def lpqK7Order9Cert0284 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 784,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1), (0, 2), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0284_valid : lpqSparseCertificateCheck lpqK7Order9Cert0284 = true := by
  decide +kernel

def lpqK7Order9Cert0285 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 785,
  edges := [(0, 5), (1, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (4, 6)],
  demands := [(0, 2), (0, 4), (1, 5), (1, 7), (1, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (2 : ℚ))), (194, ((25 : ℚ) / (2 : ℚ))), (235, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0285_valid : lpqSparseCertificateCheck lpqK7Order9Cert0285 = true := by
  decide +kernel

def lpqK7Order9Cert0286 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 787,
  edges := [(0, 7), (0, 8), (1, 3), (2, 4), (2, 5), (2, 6), (3, 4), (4, 7), (4, 8)],
  demands := [(0, 1), (0, 5), (0, 6), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(50, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0286_valid : lpqSparseCertificateCheck lpqK7Order9Cert0286 = true := by
  decide +kernel

def lpqK7Order9Cert0287 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 788,
  edges := [(0, 3), (1, 4), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (3, 4)],
  demands := [(0, 5), (0, 6), (0, 7), (0, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(50, ((25 : ℚ) / (2 : ℚ))), (193, ((25 : ℚ) / (2 : ℚ))), (251, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0287_valid : lpqSparseCertificateCheck lpqK7Order9Cert0287 = true := by
  decide +kernel

end Erdos23
