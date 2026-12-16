module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0312 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 880,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 5), (1, 6), (2, 5), (2, 6), (3, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(308, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0312_valid : lpqSparseCertificateCheck lpqOrder10Cert0312 = true := by
  decide +kernel

def lpqOrder10Cert0313 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 881,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0313_valid : lpqSparseCertificateCheck lpqOrder10Cert0313 = true := by
  decide +kernel

def lpqOrder10Cert0314 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 882,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 5), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0314_valid : lpqSparseCertificateCheck lpqOrder10Cert0314 = true := by
  decide +kernel

def lpqOrder10Cert0315 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 883,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(0, 6), (1, 6), (2, 5), (3, 5), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (48, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0315_valid : lpqSparseCertificateCheck lpqOrder10Cert0315 = true := by
  decide +kernel

def lpqOrder10Cert0316 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 884,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(1, 6), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (36, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0316_valid : lpqSparseCertificateCheck lpqOrder10Cert0316 = true := by
  decide +kernel

def lpqOrder10Cert0317 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 885,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 6), (1, 6), (2, 6)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0317_valid : lpqSparseCertificateCheck lpqOrder10Cert0317 = true := by
  decide +kernel

def lpqOrder10Cert0318 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 886,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(1, 6), (2, 6), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0318_valid : lpqSparseCertificateCheck lpqOrder10Cert0318 = true := by
  decide +kernel

def lpqOrder10Cert0319 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 887,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0319_valid : lpqSparseCertificateCheck lpqOrder10Cert0319 = true := by
  decide +kernel

def lpqOrder10Cert0320 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 888,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0320_valid : lpqSparseCertificateCheck lpqOrder10Cert0320 = true := by
  decide +kernel

def lpqOrder10Cert0321 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 889,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 5), (2, 6), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0321_valid : lpqSparseCertificateCheck lpqOrder10Cert0321 = true := by
  decide +kernel

def lpqOrder10Cert0322 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 890,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0322_valid : lpqSparseCertificateCheck lpqOrder10Cert0322 = true := by
  decide +kernel

def lpqOrder10Cert0323 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 891,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(1, 6), (2, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0323_valid : lpqSparseCertificateCheck lpqOrder10Cert0323 = true := by
  decide +kernel

def lpqOrder10Cert0324 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 892,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(2, 6), (3, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0324_valid : lpqSparseCertificateCheck lpqOrder10Cert0324 = true := by
  decide +kernel

def lpqOrder10Cert0325 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 893,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0325_valid : lpqSparseCertificateCheck lpqOrder10Cert0325 = true := by
  decide +kernel

def lpqOrder10Cert0326 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 894,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0326_valid : lpqSparseCertificateCheck lpqOrder10Cert0326 = true := by
  decide +kernel

def lpqOrder10Cert0327 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 895,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0327_valid : lpqSparseCertificateCheck lpqOrder10Cert0327 = true := by
  decide +kernel

def lpqOrder10Cert0328 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 896,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0328_valid : lpqSparseCertificateCheck lpqOrder10Cert0328 = true := by
  decide +kernel

def lpqOrder10Cert0329 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 897,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0329_valid : lpqSparseCertificateCheck lpqOrder10Cert0329 = true := by
  decide +kernel

def lpqOrder10Cert0330 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 898,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0330_valid : lpqSparseCertificateCheck lpqOrder10Cert0330 = true := by
  decide +kernel

def lpqOrder10Cert0331 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 899,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(3, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0331_valid : lpqSparseCertificateCheck lpqOrder10Cert0331 = true := by
  decide +kernel

def lpqOrder10Cert0332 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 900,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0332_valid : lpqSparseCertificateCheck lpqOrder10Cert0332 = true := by
  decide +kernel

def lpqOrder10Cert0333 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 901,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0333_valid : lpqSparseCertificateCheck lpqOrder10Cert0333 = true := by
  decide +kernel

def lpqOrder10Cert0334 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 902,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0334_valid : lpqSparseCertificateCheck lpqOrder10Cert0334 = true := by
  decide +kernel

def lpqOrder10Cert0335 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 903,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0335_valid : lpqSparseCertificateCheck lpqOrder10Cert0335 = true := by
  decide +kernel

end Erdos23
