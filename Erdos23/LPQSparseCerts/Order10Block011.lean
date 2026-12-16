module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0264 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 794,
  edges := [(0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  demands := [(0, 8), (1, 8), (2, 8)],
  weights := [25, 25, 25],
  dualCuts := [(444, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0264_valid : lpqSparseCertificateCheck lpqOrder10Cert0264 = true := by
  decide +kernel

def lpqOrder10Cert0265 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 795,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 5), (1, 6), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0265_valid : lpqSparseCertificateCheck lpqOrder10Cert0265 = true := by
  decide +kernel

def lpqOrder10Cert0266 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 796,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(1, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0266_valid : lpqSparseCertificateCheck lpqOrder10Cert0266 = true := by
  decide +kernel

def lpqOrder10Cert0267 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 797,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 6), (1, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0267_valid : lpqSparseCertificateCheck lpqOrder10Cert0267 = true := by
  decide +kernel

def lpqOrder10Cert0268 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 798,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(1, 6), (2, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0268_valid : lpqSparseCertificateCheck lpqOrder10Cert0268 = true := by
  decide +kernel

def lpqOrder10Cert0269 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 799,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0269_valid : lpqSparseCertificateCheck lpqOrder10Cert0269 = true := by
  decide +kernel

def lpqOrder10Cert0270 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 800,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0270_valid : lpqSparseCertificateCheck lpqOrder10Cert0270 = true := by
  decide +kernel

def lpqOrder10Cert0271 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 801,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0271_valid : lpqSparseCertificateCheck lpqOrder10Cert0271 = true := by
  decide +kernel

def lpqOrder10Cert0272 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 802,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0272_valid : lpqSparseCertificateCheck lpqOrder10Cert0272 = true := by
  decide +kernel

def lpqOrder10Cert0273 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 803,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0273_valid : lpqSparseCertificateCheck lpqOrder10Cert0273 = true := by
  decide +kernel

def lpqOrder10Cert0274 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 804,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(2, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0274_valid : lpqSparseCertificateCheck lpqOrder10Cert0274 = true := by
  decide +kernel

def lpqOrder10Cert0275 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 805,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0275_valid : lpqSparseCertificateCheck lpqOrder10Cert0275 = true := by
  decide +kernel

def lpqOrder10Cert0276 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 806,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0276_valid : lpqSparseCertificateCheck lpqOrder10Cert0276 = true := by
  decide +kernel

def lpqOrder10Cert0277 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 807,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0277_valid : lpqSparseCertificateCheck lpqOrder10Cert0277 = true := by
  decide +kernel

def lpqOrder10Cert0278 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 808,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0278_valid : lpqSparseCertificateCheck lpqOrder10Cert0278 = true := by
  decide +kernel

def lpqOrder10Cert0279 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 815,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0279_valid : lpqSparseCertificateCheck lpqOrder10Cert0279 = true := by
  decide +kernel

def lpqOrder10Cert0280 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 827,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0280_valid : lpqSparseCertificateCheck lpqOrder10Cert0280 = true := by
  decide +kernel

def lpqOrder10Cert0281 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 828,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0281_valid : lpqSparseCertificateCheck lpqOrder10Cert0281 = true := by
  decide +kernel

def lpqOrder10Cert0282 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 829,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0282_valid : lpqSparseCertificateCheck lpqOrder10Cert0282 = true := by
  decide +kernel

def lpqOrder10Cert0283 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 830,
  edges := [(0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0283_valid : lpqSparseCertificateCheck lpqOrder10Cert0283 = true := by
  decide +kernel

def lpqOrder10Cert0284 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 839,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (5, 9), (6, 9)],
  demands := [(2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0284_valid : lpqSparseCertificateCheck lpqOrder10Cert0284 = true := by
  decide +kernel

def lpqOrder10Cert0285 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 840,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9), (6, 9)],
  demands := [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (12, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0285_valid : lpqSparseCertificateCheck lpqOrder10Cert0285 = true := by
  decide +kernel

def lpqOrder10Cert0286 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 841,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(2, 5), (2, 6), (3, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0286_valid : lpqSparseCertificateCheck lpqOrder10Cert0286 = true := by
  decide +kernel

def lpqOrder10Cert0287 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 842,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(3, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0287_valid : lpqSparseCertificateCheck lpqOrder10Cert0287 = true := by
  decide +kernel

end Erdos23
