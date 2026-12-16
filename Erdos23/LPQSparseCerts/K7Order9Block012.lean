module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0288 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 789,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 7), (3, 8), (4, 6), (5, 6)],
  demands := [(0, 2), (0, 6), (1, 7), (1, 8), (2, 3), (5, 7), (5, 8)],
  weights := [49, 25, 25, 25, 25, 25, 25],
  dualCuts := [(51, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0288_valid : lpqSparseCertificateCheck lpqK7Order9Cert0288 = true := by
  decide +kernel

def lpqK7Order9Cert0289 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 790,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6)],
  demands := [(0, 2), (0, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(51, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0289_valid : lpqSparseCertificateCheck lpqK7Order9Cert0289 = true := by
  decide +kernel

def lpqK7Order9Cert0290 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 791,
  edges := [(0, 6), (1, 4), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 4), (1, 6), (1, 7), (1, 8), (2, 4)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0290_valid : lpqSparseCertificateCheck lpqK7Order9Cert0290 = true := by
  decide +kernel

def lpqK7Order9Cert0291 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 792,
  edges := [(0, 7), (0, 8), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  demands := [(0, 1), (0, 3), (1, 2), (4, 7), (4, 8)],
  weights := [49, 25, 25, 25, 25],
  dualCuts := [(13, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0291_valid : lpqSparseCertificateCheck lpqK7Order9Cert0291 = true := by
  decide +kernel

def lpqK7Order9Cert0292 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 793,
  edges := [(0, 7), (0, 8), (1, 4), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0292_valid : lpqSparseCertificateCheck lpqK7Order9Cert0292 = true := by
  decide +kernel

def lpqK7Order9Cert0293 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 794,
  edges := [(0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4)],
  demands := [(0, 3), (0, 5), (0, 6), (1, 5), (1, 6), (2, 7), (2, 8)],
  weights := [25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(54, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0293_valid : lpqSparseCertificateCheck lpqK7Order9Cert0293 = true := by
  decide +kernel

def lpqK7Order9Cert0294 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 800,
  edges := [(0, 6), (1, 5), (2, 4), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 6)],
  demands := [(0, 2), (1, 7), (1, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(194, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0294_valid : lpqSparseCertificateCheck lpqK7Order9Cert0294 = true := by
  decide +kernel

def lpqK7Order9Cert0295 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 801,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8)],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(50, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0295_valid : lpqSparseCertificateCheck lpqK7Order9Cert0295 = true := by
  decide +kernel

def lpqK7Order9Cert0296 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 804,
  edges := [(0, 7), (0, 8), (1, 2), (1, 4), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 1), (0, 5), (0, 6)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0296_valid : lpqSparseCertificateCheck lpqK7Order9Cert0296 = true := by
  decide +kernel

def lpqK7Order9Cert0297 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 805,
  edges := [(0, 8), (1, 6), (2, 7), (2, 8), (3, 5), (3, 8), (4, 5), (4, 7), (6, 7)],
  demands := [(0, 4), (0, 6), (1, 5), (1, 8), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0297_valid : lpqSparseCertificateCheck lpqK7Order9Cert0297 = true := by
  decide +kernel

def lpqK7Order9Cert0298 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 806,
  edges := [(0, 7), (1, 5), (2, 7), (2, 8), (3, 4), (3, 8), (4, 6), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 3), (0, 5), (1, 4), (1, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0298_valid : lpqSparseCertificateCheck lpqK7Order9Cert0298 = true := by
  decide +kernel

def lpqK7Order9Cert0299 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 807,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 5)],
  demands := [(0, 3), (0, 5), (1, 6), (1, 7), (1, 8), (2, 5), (4, 6)],
  weights := [25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(25, ((25 : ℚ) / (1 : ℚ))), (223, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0299_valid : lpqSparseCertificateCheck lpqK7Order9Cert0299 = true := by
  decide +kernel

def lpqK7Order9Cert0300 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 808,
  edges := [(0, 4), (1, 3), (2, 6), (2, 7), (2, 8), (3, 6), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2), (0, 3), (1, 4), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0300_valid : lpqSparseCertificateCheck lpqK7Order9Cert0300 = true := by
  decide +kernel

def lpqK7Order9Cert0301 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 810,
  edges := [(0, 5), (1, 4), (1, 7), (1, 8), (2, 3), (2, 6), (3, 4), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 3), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(239, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0301_valid : lpqSparseCertificateCheck lpqK7Order9Cert0301 = true := by
  decide +kernel

def lpqK7Order9Cert0302 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 812,
  edges := [(0, 4), (1, 5), (1, 7), (1, 8), (2, 3), (2, 6), (3, 5), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 3)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0302_valid : lpqSparseCertificateCheck lpqK7Order9Cert0302 = true := by
  decide +kernel

def lpqK7Order9Cert0303 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 816,
  edges := [(0, 8), (1, 6), (2, 7), (2, 8), (3, 4), (3, 7), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 3), (1, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0303_valid : lpqSparseCertificateCheck lpqK7Order9Cert0303 = true := by
  decide +kernel

def lpqK7Order9Cert0304 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 817,
  edges := [(0, 4), (1, 3), (2, 4), (2, 7), (2, 8), (3, 7), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 3), (0, 5), (0, 6), (1, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(247, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0304_valid : lpqSparseCertificateCheck lpqK7Order9Cert0304 = true := by
  decide +kernel

def lpqK7Order9Cert0305 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 818,
  edges := [(0, 6), (1, 3), (1, 5), (2, 3), (2, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0305_valid : lpqSparseCertificateCheck lpqK7Order9Cert0305 = true := by
  decide +kernel

def lpqK7Order9Cert0306 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 819,
  edges := [(0, 5), (1, 2), (1, 6), (2, 4), (3, 4), (3, 5), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0306_valid : lpqSparseCertificateCheck lpqK7Order9Cert0306 = true := by
  decide +kernel

def lpqK7Order9Cert0307 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 824,
  edges := [(0, 7), (0, 8), (1, 6), (2, 4), (3, 5), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 2), (1, 4), (2, 6)],
  weights := [25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0307_valid : lpqSparseCertificateCheck lpqK7Order9Cert0307 = true := by
  decide +kernel

def lpqK7Order9Cert0308 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 825,
  edges := [(0, 3), (1, 2), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (0, 5), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0308_valid : lpqSparseCertificateCheck lpqK7Order9Cert0308 = true := by
  decide +kernel

def lpqK7Order9Cert0309 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 827,
  edges := [(0, 7), (0, 8), (1, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0309_valid : lpqSparseCertificateCheck lpqK7Order9Cert0309 = true := by
  decide +kernel

def lpqK7Order9Cert0310 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 828,
  edges := [(0, 5), (0, 6), (1, 2), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0310_valid : lpqSparseCertificateCheck lpqK7Order9Cert0310 = true := by
  decide +kernel

def lpqK7Order9Cert0311 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 836,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 7), (5, 8)],
  demands := [(0, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0311_valid : lpqSparseCertificateCheck lpqK7Order9Cert0311 = true := by
  decide +kernel

end Erdos23
