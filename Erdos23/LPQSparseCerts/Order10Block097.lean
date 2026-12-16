module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2328 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5823,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(3, 4), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (68, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2328_valid : lpqSparseCertificateCheck lpqOrder10Cert2328 = true := by
  decide +kernel

def lpqOrder10Cert2329 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5824,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2329_valid : lpqSparseCertificateCheck lpqOrder10Cert2329 = true := by
  decide +kernel

def lpqOrder10Cert2330 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5825,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2330_valid : lpqSparseCertificateCheck lpqOrder10Cert2330 = true := by
  decide +kernel

def lpqOrder10Cert2331 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5826,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2331_valid : lpqSparseCertificateCheck lpqOrder10Cert2331 = true := by
  decide +kernel

def lpqOrder10Cert2332 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5836,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (334, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2332_valid : lpqSparseCertificateCheck lpqOrder10Cert2332 = true := by
  decide +kernel

def lpqOrder10Cert2333 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5837,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (1, 2), (1, 3), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (326, ((73 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2333_valid : lpqSparseCertificateCheck lpqOrder10Cert2333 = true := by
  decide +kernel

def lpqOrder10Cert2334 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5838,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (326, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2334_valid : lpqSparseCertificateCheck lpqOrder10Cert2334 = true := by
  decide +kernel

def lpqOrder10Cert2335 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5841,
  edges := [(0, 5), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2335_valid : lpqSparseCertificateCheck lpqOrder10Cert2335 = true := by
  decide +kernel

def lpqOrder10Cert2336 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5842,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25, 49, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (412, ((73 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2336_valid : lpqSparseCertificateCheck lpqOrder10Cert2336 = true := by
  decide +kernel

def lpqOrder10Cert2337 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5845,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (3, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2337_valid : lpqSparseCertificateCheck lpqOrder10Cert2337 = true := by
  decide +kernel

def lpqOrder10Cert2338 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5846,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2338_valid : lpqSparseCertificateCheck lpqOrder10Cert2338 = true := by
  decide +kernel

def lpqOrder10Cert2339 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5847,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2339_valid : lpqSparseCertificateCheck lpqOrder10Cert2339 = true := by
  decide +kernel

def lpqOrder10Cert2340 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5849,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8)],
  weights := [25, 49, 25, 25, 25, 25],
  dualCuts := [(16, ((49 : ℚ) / (2 : ℚ))), (33, ((49 : ℚ) / (2 : ℚ))), (49, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2340_valid : lpqSparseCertificateCheck lpqOrder10Cert2340 = true := by
  decide +kernel

def lpqOrder10Cert2341 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5850,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2341_valid : lpqSparseCertificateCheck lpqOrder10Cert2341 = true := by
  decide +kernel

def lpqOrder10Cert2342 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5855,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2342_valid : lpqSparseCertificateCheck lpqOrder10Cert2342 = true := by
  decide +kernel

def lpqOrder10Cert2343 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5864,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (66, ((24 : ℚ) / (1 : ℚ))), (413, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2343_valid : lpqSparseCertificateCheck lpqOrder10Cert2343 = true := by
  decide +kernel

def lpqOrder10Cert2344 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5867,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2344_valid : lpqSparseCertificateCheck lpqOrder10Cert2344 = true := by
  decide +kernel

def lpqOrder10Cert2345 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5868,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2345_valid : lpqSparseCertificateCheck lpqOrder10Cert2345 = true := by
  decide +kernel

def lpqOrder10Cert2346 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5869,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (12, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2346_valid : lpqSparseCertificateCheck lpqOrder10Cert2346 = true := by
  decide +kernel

def lpqOrder10Cert2347 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5873,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2347_valid : lpqSparseCertificateCheck lpqOrder10Cert2347 = true := by
  decide +kernel

def lpqOrder10Cert2348 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5876,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2348_valid : lpqSparseCertificateCheck lpqOrder10Cert2348 = true := by
  decide +kernel

def lpqOrder10Cert2349 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5877,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2349_valid : lpqSparseCertificateCheck lpqOrder10Cert2349 = true := by
  decide +kernel

def lpqOrder10Cert2350 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5878,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2350_valid : lpqSparseCertificateCheck lpqOrder10Cert2350 = true := by
  decide +kernel

def lpqOrder10Cert2351 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5884,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2351_valid : lpqSparseCertificateCheck lpqOrder10Cert2351 = true := by
  decide +kernel

end Erdos23
