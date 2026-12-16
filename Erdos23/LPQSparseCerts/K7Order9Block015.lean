module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0360 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 979,
  edges := [(0, 4), (1, 5), (1, 6), (2, 3), (2, 7), (2, 8), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 2), (0, 6), (3, 4)],
  weights := [25, 25, 25],
  dualCuts := [(247, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0360_valid : lpqSparseCertificateCheck lpqK7Order9Cert0360 = true := by
  decide +kernel

def lpqK7Order9Cert0361 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 981,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (2, 3), (2, 6), (2, 7), (2, 8), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0361_valid : lpqSparseCertificateCheck lpqK7Order9Cert0361 = true := by
  decide +kernel

def lpqK7Order9Cert0362 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 982,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0362_valid : lpqSparseCertificateCheck lpqK7Order9Cert0362 = true := by
  decide +kernel

def lpqK7Order9Cert0363 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 984,
  edges := [(0, 3), (1, 2), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0363_valid : lpqSparseCertificateCheck lpqK7Order9Cert0363 = true := by
  decide +kernel

def lpqK7Order9Cert0364 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 988,
  edges := [(0, 6), (1, 4), (1, 5), (2, 3), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0364_valid : lpqSparseCertificateCheck lpqK7Order9Cert0364 = true := by
  decide +kernel

def lpqK7Order9Cert0365 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 991,
  edges := [(0, 4), (0, 5), (1, 3), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0365_valid : lpqSparseCertificateCheck lpqK7Order9Cert0365 = true := by
  decide +kernel

def lpqK7Order9Cert0366 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 997,
  edges := [(0, 3), (1, 2), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2), (1, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0366_valid : lpqSparseCertificateCheck lpqK7Order9Cert0366 = true := by
  decide +kernel

def lpqK7Order9Cert0367 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 998,
  edges := [(0, 6), (1, 4), (1, 5), (2, 3), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0367_valid : lpqSparseCertificateCheck lpqK7Order9Cert0367 = true := by
  decide +kernel

def lpqK7Order9Cert0368 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 999,
  edges := [(0, 5), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0368_valid : lpqSparseCertificateCheck lpqK7Order9Cert0368 = true := by
  decide +kernel

def lpqK7Order9Cert0369 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1003,
  edges := [(0, 4), (0, 5), (1, 3), (2, 3), (2, 6), (2, 7), (2, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0369_valid : lpqSparseCertificateCheck lpqK7Order9Cert0369 = true := by
  decide +kernel

def lpqK7Order9Cert0370 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1005,
  edges := [(0, 2), (1, 2), (1, 5), (1, 6), (1, 7), (1, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0370_valid : lpqSparseCertificateCheck lpqK7Order9Cert0370 = true := by
  decide +kernel

def lpqK7Order9Cert0371 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1006,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (2, 3), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0371_valid : lpqSparseCertificateCheck lpqK7Order9Cert0371 = true := by
  decide +kernel

def lpqK7Order9Cert0372 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1008,
  edges := [(0, 1), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0372_valid : lpqSparseCertificateCheck lpqK7Order9Cert0372 = true := by
  decide +kernel

def lpqK7Order9Cert0373 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1015,
  edges := [(0, 4), (1, 3), (2, 3), (2, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (1, 7), (1, 8), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0373_valid : lpqSparseCertificateCheck lpqK7Order9Cert0373 = true := by
  decide +kernel

def lpqK7Order9Cert0374 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1017,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 2), (0, 5), (0, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(59, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0374_valid : lpqSparseCertificateCheck lpqK7Order9Cert0374 = true := by
  decide +kernel

def lpqK7Order9Cert0375 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1018,
  edges := [(0, 7), (0, 8), (1, 2), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0375_valid : lpqSparseCertificateCheck lpqK7Order9Cert0375 = true := by
  decide +kernel

def lpqK7Order9Cert0376 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1020,
  edges := [(0, 7), (0, 8), (1, 4), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  demands := [(0, 1), (0, 3), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(61, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0376_valid : lpqSparseCertificateCheck lpqK7Order9Cert0376 = true := by
  decide +kernel

def lpqK7Order9Cert0377 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1021,
  edges := [(0, 2), (1, 2), (1, 5), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0377_valid : lpqSparseCertificateCheck lpqK7Order9Cert0377 = true := by
  decide +kernel

def lpqK7Order9Cert0378 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1023,
  edges := [(0, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0378_valid : lpqSparseCertificateCheck lpqK7Order9Cert0378 = true := by
  decide +kernel

def lpqK7Order9Cert0379 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1027,
  edges := [(0, 2), (0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [(1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0379_valid : lpqSparseCertificateCheck lpqK7Order9Cert0379 = true := by
  decide +kernel

def lpqK7Order9Cert0380 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1028,
  edges := [(0, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  demands := [(0, 5), (0, 6), (2, 3), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(60, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0380_valid : lpqSparseCertificateCheck lpqK7Order9Cert0380 = true := by
  decide +kernel

def lpqK7Order9Cert0381 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1030,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  demands := [(0, 4), (0, 5), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(29, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0381_valid : lpqSparseCertificateCheck lpqK7Order9Cert0381 = true := by
  decide +kernel

def lpqK7Order9Cert0382 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1031,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0382_valid : lpqSparseCertificateCheck lpqK7Order9Cert0382 = true := by
  decide +kernel

def lpqK7Order9Cert0383 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1032,
  edges := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0383_valid : lpqSparseCertificateCheck lpqK7Order9Cert0383 = true := by
  decide +kernel

end Erdos23
