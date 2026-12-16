module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0360 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 935,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0360_valid : lpqSparseCertificateCheck lpqOrder10Cert0360 = true := by
  decide +kernel

def lpqOrder10Cert0361 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 936,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0361_valid : lpqSparseCertificateCheck lpqOrder10Cert0361 = true := by
  decide +kernel

def lpqOrder10Cert0362 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 950,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ))), (128, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0362_valid : lpqSparseCertificateCheck lpqOrder10Cert0362 = true := by
  decide +kernel

def lpqOrder10Cert0363 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 967,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(349, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0363_valid : lpqSparseCertificateCheck lpqOrder10Cert0363 = true := by
  decide +kernel

def lpqOrder10Cert0364 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 970,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 1), (0, 3), (0, 4), (0, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(349, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0364_valid : lpqSparseCertificateCheck lpqOrder10Cert0364 = true := by
  decide +kernel

def lpqOrder10Cert0365 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 971,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 7), (7, 8)],
  weights := [25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0365_valid : lpqSparseCertificateCheck lpqOrder10Cert0365 = true := by
  decide +kernel

def lpqOrder10Cert0366 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 985,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0366_valid : lpqSparseCertificateCheck lpqOrder10Cert0366 = true := by
  decide +kernel

def lpqOrder10Cert0367 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 986,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0367_valid : lpqSparseCertificateCheck lpqOrder10Cert0367 = true := by
  decide +kernel

def lpqOrder10Cert0368 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 987,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (2 : ℚ))), (284, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0368_valid : lpqSparseCertificateCheck lpqOrder10Cert0368 = true := by
  decide +kernel

def lpqOrder10Cert0369 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 988,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0369_valid : lpqSparseCertificateCheck lpqOrder10Cert0369 = true := by
  decide +kernel

def lpqOrder10Cert0370 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 989,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0370_valid : lpqSparseCertificateCheck lpqOrder10Cert0370 = true := by
  decide +kernel

def lpqOrder10Cert0371 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 994,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 9), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(195, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0371_valid : lpqSparseCertificateCheck lpqOrder10Cert0371 = true := by
  decide +kernel

def lpqOrder10Cert0372 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1003,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(2, 9), (3, 8), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(381, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0372_valid : lpqSparseCertificateCheck lpqOrder10Cert0372 = true := by
  decide +kernel

def lpqOrder10Cert0373 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1005,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(3, 7), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(64, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0373_valid : lpqSparseCertificateCheck lpqOrder10Cert0373 = true := by
  decide +kernel

def lpqOrder10Cert0374 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1008,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0374_valid : lpqSparseCertificateCheck lpqOrder10Cert0374 = true := by
  decide +kernel

def lpqOrder10Cert0375 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1027,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(132, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0375_valid : lpqSparseCertificateCheck lpqOrder10Cert0375 = true := by
  decide +kernel

def lpqOrder10Cert0376 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1030,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0376_valid : lpqSparseCertificateCheck lpqOrder10Cert0376 = true := by
  decide +kernel

def lpqOrder10Cert0377 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1036,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(2, 6), (2, 7), (3, 6), (3, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ))), (134, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0377_valid : lpqSparseCertificateCheck lpqOrder10Cert0377 = true := by
  decide +kernel

def lpqOrder10Cert0378 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1045,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(345, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0378_valid : lpqSparseCertificateCheck lpqOrder10Cert0378 = true := by
  decide +kernel

def lpqOrder10Cert0379 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1047,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 1), (0, 4), (0, 5), (1, 3), (3, 4), (3, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(345, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0379_valid : lpqSparseCertificateCheck lpqOrder10Cert0379 = true := by
  decide +kernel

def lpqOrder10Cert0380 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1048,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 3), (3, 4), (3, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0380_valid : lpqSparseCertificateCheck lpqOrder10Cert0380 = true := by
  decide +kernel

def lpqOrder10Cert0381 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1051,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 1), (0, 4), (0, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25],
  dualCuts := [(64, ((24 : ℚ) / (1 : ℚ))), (345, ((1 : ℚ) / (1 : ℚ))), (479, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0381_valid : lpqSparseCertificateCheck lpqOrder10Cert0381 = true := by
  decide +kernel

def lpqOrder10Cert0382 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1052,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 7), (7, 8)],
  weights := [25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0382_valid : lpqSparseCertificateCheck lpqOrder10Cert0382 = true := by
  decide +kernel

def lpqOrder10Cert0383 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1062,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(345, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0383_valid : lpqSparseCertificateCheck lpqOrder10Cert0383 = true := by
  decide +kernel

end Erdos23
