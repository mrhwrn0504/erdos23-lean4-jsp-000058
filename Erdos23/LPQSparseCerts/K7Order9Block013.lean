module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0312 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 839,
  edges := [(0, 6), (1, 5), (2, 4), (2, 6), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6)],
  demands := [(1, 7), (1, 8)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0312_valid : lpqSparseCertificateCheck lpqK7Order9Cert0312 = true := by
  decide +kernel

def lpqK7Order9Cert0313 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 841,
  edges := [(0, 6), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 6), (5, 6), (5, 7), (5, 8)],
  demands := [(1, 2), (2, 7), (2, 8)],
  weights := [25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0313_valid : lpqSparseCertificateCheck lpqK7Order9Cert0313 = true := by
  decide +kernel

def lpqK7Order9Cert0314 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 843,
  edges := [(0, 8), (1, 7), (2, 6), (3, 6), (3, 8), (4, 5), (4, 8), (5, 7), (6, 7), (7, 8)],
  demands := [(0, 2), (2, 4)],
  weights := [25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0314_valid : lpqSparseCertificateCheck lpqK7Order9Cert0314 = true := by
  decide +kernel

def lpqK7Order9Cert0315 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 844,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0315_valid : lpqSparseCertificateCheck lpqK7Order9Cert0315 = true := by
  decide +kernel

def lpqK7Order9Cert0316 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 848,
  edges := [(0, 2), (1, 4), (1, 7), (1, 8), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 1), (0, 5), (0, 6)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0316_valid : lpqSparseCertificateCheck lpqK7Order9Cert0316 = true := by
  decide +kernel

def lpqK7Order9Cert0317 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 857,
  edges := [(0, 2), (1, 3), (1, 4), (1, 7), (1, 8), (2, 5), (2, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (2, 3), (2, 4)],
  weights := [25, 25, 25],
  dualCuts := [(253, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0317_valid : lpqSparseCertificateCheck lpqK7Order9Cert0317 = true := by
  decide +kernel

def lpqK7Order9Cert0318 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 858,
  edges := [(0, 2), (1, 2), (1, 3), (1, 4), (1, 7), (1, 8), (2, 5), (2, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0318_valid : lpqSparseCertificateCheck lpqK7Order9Cert0318 = true := by
  decide +kernel

def lpqK7Order9Cert0319 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 862,
  edges := [(0, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0319_valid : lpqSparseCertificateCheck lpqK7Order9Cert0319 = true := by
  decide +kernel

def lpqK7Order9Cert0320 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 864,
  edges := [(0, 1), (0, 7), (0, 8), (1, 2), (2, 5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0320_valid : lpqSparseCertificateCheck lpqK7Order9Cert0320 = true := by
  decide +kernel

def lpqK7Order9Cert0321 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 866,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (3, 8), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7), (7, 8)],
  demands := [(0, 2), (2, 3)],
  weights := [25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0321_valid : lpqSparseCertificateCheck lpqK7Order9Cert0321 = true := by
  decide +kernel

def lpqK7Order9Cert0322 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 867,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 8), (4, 5), (4, 6), (5, 7), (6, 7), (7, 8)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0322_valid : lpqSparseCertificateCheck lpqK7Order9Cert0322 = true := by
  decide +kernel

def lpqK7Order9Cert0323 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 868,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 8), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7)],
  demands := [(0, 7), (1, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0323_valid : lpqSparseCertificateCheck lpqK7Order9Cert0323 = true := by
  decide +kernel

def lpqK7Order9Cert0324 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 869,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 8), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7), (7, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0324_valid : lpqSparseCertificateCheck lpqK7Order9Cert0324 = true := by
  decide +kernel

def lpqK7Order9Cert0325 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 875,
  edges := [(0, 8), (1, 7), (2, 6), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0325_valid : lpqSparseCertificateCheck lpqK7Order9Cert0325 = true := by
  decide +kernel

def lpqK7Order9Cert0326 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 876,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8)],
  demands := [(0, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0326_valid : lpqSparseCertificateCheck lpqK7Order9Cert0326 = true := by
  decide +kernel

def lpqK7Order9Cert0327 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 877,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0327_valid : lpqSparseCertificateCheck lpqK7Order9Cert0327 = true := by
  decide +kernel

def lpqK7Order9Cert0328 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 882,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6)],
  demands := [(1, 7), (1, 8)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0328_valid : lpqSparseCertificateCheck lpqK7Order9Cert0328 = true := by
  decide +kernel

def lpqK7Order9Cert0329 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 883,
  edges := [(0, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0329_valid : lpqSparseCertificateCheck lpqK7Order9Cert0329 = true := by
  decide +kernel

def lpqK7Order9Cert0330 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 884,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0330_valid : lpqSparseCertificateCheck lpqK7Order9Cert0330 = true := by
  decide +kernel

def lpqK7Order9Cert0331 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 888,
  edges := [(0, 6), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 7), (4, 8), (5, 6)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0331_valid : lpqSparseCertificateCheck lpqK7Order9Cert0331 = true := by
  decide +kernel

def lpqK7Order9Cert0332 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 889,
  edges := [(0, 6), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0332_valid : lpqSparseCertificateCheck lpqK7Order9Cert0332 = true := by
  decide +kernel

def lpqK7Order9Cert0333 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 895,
  edges := [(0, 2), (1, 2), (1, 7), (1, 8), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 5), (0, 6), (2, 3), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(253, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0333_valid : lpqSparseCertificateCheck lpqK7Order9Cert0333 = true := by
  decide +kernel

def lpqK7Order9Cert0334 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 896,
  edges := [(0, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0334_valid : lpqSparseCertificateCheck lpqK7Order9Cert0334 = true := by
  decide +kernel

def lpqK7Order9Cert0335 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 900,
  edges := [(0, 2), (1, 2), (1, 5), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0335_valid : lpqSparseCertificateCheck lpqK7Order9Cert0335 = true := by
  decide +kernel

end Erdos23
