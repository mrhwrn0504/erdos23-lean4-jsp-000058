module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0288 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 843,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 5), (1, 6), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0288_valid : lpqSparseCertificateCheck lpqOrder10Cert0288 = true := by
  decide +kernel

def lpqOrder10Cert0289 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 844,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 5), (2, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0289_valid : lpqSparseCertificateCheck lpqOrder10Cert0289 = true := by
  decide +kernel

def lpqOrder10Cert0290 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 845,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0290_valid : lpqSparseCertificateCheck lpqOrder10Cert0290 = true := by
  decide +kernel

def lpqOrder10Cert0291 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 849,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0291_valid : lpqSparseCertificateCheck lpqOrder10Cert0291 = true := by
  decide +kernel

def lpqOrder10Cert0292 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 850,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(3, 5), (3, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0292_valid : lpqSparseCertificateCheck lpqOrder10Cert0292 = true := by
  decide +kernel

def lpqOrder10Cert0293 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 851,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0293_valid : lpqSparseCertificateCheck lpqOrder10Cert0293 = true := by
  decide +kernel

def lpqOrder10Cert0294 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 857,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0294_valid : lpqSparseCertificateCheck lpqOrder10Cert0294 = true := by
  decide +kernel

def lpqOrder10Cert0295 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 858,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(1, 6), (2, 5), (3, 4), (3, 5), (3, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (48, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0295_valid : lpqSparseCertificateCheck lpqOrder10Cert0295 = true := by
  decide +kernel

def lpqOrder10Cert0296 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 859,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(2, 5), (3, 4), (3, 5), (3, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0296_valid : lpqSparseCertificateCheck lpqOrder10Cert0296 = true := by
  decide +kernel

def lpqOrder10Cert0297 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 860,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(1, 6), (2, 5), (3, 5), (5, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0297_valid : lpqSparseCertificateCheck lpqOrder10Cert0297 = true := by
  decide +kernel

def lpqOrder10Cert0298 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 861,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(2, 5), (3, 5), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0298_valid : lpqSparseCertificateCheck lpqOrder10Cert0298 = true := by
  decide +kernel

def lpqOrder10Cert0299 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 862,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 6), (1, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0299_valid : lpqSparseCertificateCheck lpqOrder10Cert0299 = true := by
  decide +kernel

def lpqOrder10Cert0300 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 863,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(1, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0300_valid : lpqSparseCertificateCheck lpqOrder10Cert0300 = true := by
  decide +kernel

def lpqOrder10Cert0301 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 864,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0301_valid : lpqSparseCertificateCheck lpqOrder10Cert0301 = true := by
  decide +kernel

def lpqOrder10Cert0302 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 869,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0302_valid : lpqSparseCertificateCheck lpqOrder10Cert0302 = true := by
  decide +kernel

def lpqOrder10Cert0303 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 870,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(3, 4), (3, 5), (3, 6), (5, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0303_valid : lpqSparseCertificateCheck lpqOrder10Cert0303 = true := by
  decide +kernel

def lpqOrder10Cert0304 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 871,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(2, 6), (3, 5), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0304_valid : lpqSparseCertificateCheck lpqOrder10Cert0304 = true := by
  decide +kernel

def lpqOrder10Cert0305 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 872,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(3, 5), (5, 6)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0305_valid : lpqSparseCertificateCheck lpqOrder10Cert0305 = true := by
  decide +kernel

def lpqOrder10Cert0306 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 873,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0306_valid : lpqSparseCertificateCheck lpqOrder10Cert0306 = true := by
  decide +kernel

def lpqOrder10Cert0307 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 874,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(2, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0307_valid : lpqSparseCertificateCheck lpqOrder10Cert0307 = true := by
  decide +kernel

def lpqOrder10Cert0308 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 875,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0308_valid : lpqSparseCertificateCheck lpqOrder10Cert0308 = true := by
  decide +kernel

def lpqOrder10Cert0309 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 877,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0309_valid : lpqSparseCertificateCheck lpqOrder10Cert0309 = true := by
  decide +kernel

def lpqOrder10Cert0310 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 878,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0310_valid : lpqSparseCertificateCheck lpqOrder10Cert0310 = true := by
  decide +kernel

def lpqOrder10Cert0311 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 879,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0311_valid : lpqSparseCertificateCheck lpqOrder10Cert0311 = true := by
  decide +kernel

end Erdos23
