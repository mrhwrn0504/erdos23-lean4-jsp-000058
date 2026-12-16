module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0168 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 436,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0168_valid : lpqSparseCertificateCheck lpqK7Order9Cert0168 = true := by
  decide +kernel

def lpqK7Order9Cert0169 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 437,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0169_valid : lpqSparseCertificateCheck lpqK7Order9Cert0169 = true := by
  decide +kernel

def lpqK7Order9Cert0170 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 442,
  edges := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 6), (1, 7), (1, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0170_valid : lpqSparseCertificateCheck lpqK7Order9Cert0170 = true := by
  decide +kernel

def lpqK7Order9Cert0171 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 443,
  edges := [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0171_valid : lpqSparseCertificateCheck lpqK7Order9Cert0171 = true := by
  decide +kernel

def lpqK7Order9Cert0172 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 447,
  edges := [(0, 5), (1, 4), (2, 3), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (0, 2), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (255, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0172_valid : lpqSparseCertificateCheck lpqK7Order9Cert0172 = true := by
  decide +kernel

def lpqK7Order9Cert0173 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 448,
  edges := [(0, 5), (1, 4), (2, 3), (2, 6), (2, 7), (2, 8), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (1, 3)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0173_valid : lpqSparseCertificateCheck lpqK7Order9Cert0173 = true := by
  decide +kernel

def lpqK7Order9Cert0174 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 449,
  edges := [(0, 6), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0174_valid : lpqSparseCertificateCheck lpqK7Order9Cert0174 = true := by
  decide +kernel

def lpqK7Order9Cert0175 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 450,
  edges := [(0, 5), (1, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (2, 7), (2, 8), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0175_valid : lpqSparseCertificateCheck lpqK7Order9Cert0175 = true := by
  decide +kernel

def lpqK7Order9Cert0176 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 452,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (2, 3), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0176_valid : lpqSparseCertificateCheck lpqK7Order9Cert0176 = true := by
  decide +kernel

def lpqK7Order9Cert0177 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 453,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (2, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0177_valid : lpqSparseCertificateCheck lpqK7Order9Cert0177 = true := by
  decide +kernel

def lpqK7Order9Cert0178 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 454,
  edges := [(0, 3), (0, 4), (0, 7), (0, 8), (1, 5), (1, 6), (2, 5), (2, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(1, 3), (1, 4), (2, 3), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0178_valid : lpqSparseCertificateCheck lpqK7Order9Cert0178 = true := by
  decide +kernel

def lpqK7Order9Cert0179 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 455,
  edges := [(0, 6), (1, 5), (2, 4), (2, 6), (3, 4), (3, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 3), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0179_valid : lpqSparseCertificateCheck lpqK7Order9Cert0179 = true := by
  decide +kernel

def lpqK7Order9Cert0180 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 456,
  edges := [(0, 6), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8)],
  demands := [(0, 7), (0, 8)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0180_valid : lpqSparseCertificateCheck lpqK7Order9Cert0180 = true := by
  decide +kernel

def lpqK7Order9Cert0181 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 457,
  edges := [(0, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0181_valid : lpqSparseCertificateCheck lpqK7Order9Cert0181 = true := by
  decide +kernel

def lpqK7Order9Cert0182 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 458,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0182_valid : lpqSparseCertificateCheck lpqK7Order9Cert0182 = true := by
  decide +kernel

def lpqK7Order9Cert0183 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 459,
  edges := [(0, 3), (0, 4), (1, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0183_valid : lpqSparseCertificateCheck lpqK7Order9Cert0183 = true := by
  decide +kernel

def lpqK7Order9Cert0184 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 460,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0184_valid : lpqSparseCertificateCheck lpqK7Order9Cert0184 = true := by
  decide +kernel

def lpqK7Order9Cert0185 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 461,
  edges := [(0, 5), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0185_valid : lpqSparseCertificateCheck lpqK7Order9Cert0185 = true := by
  decide +kernel

def lpqK7Order9Cert0186 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 462,
  edges := [(0, 1), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0186_valid : lpqSparseCertificateCheck lpqK7Order9Cert0186 = true := by
  decide +kernel

def lpqK7Order9Cert0187 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 463,
  edges := [(0, 3), (0, 4), (1, 2), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0187_valid : lpqSparseCertificateCheck lpqK7Order9Cert0187 = true := by
  decide +kernel

def lpqK7Order9Cert0188 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 464,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 6), (1, 7), (1, 8), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0188_valid : lpqSparseCertificateCheck lpqK7Order9Cert0188 = true := by
  decide +kernel

def lpqK7Order9Cert0189 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 465,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0189_valid : lpqSparseCertificateCheck lpqK7Order9Cert0189 = true := by
  decide +kernel

def lpqK7Order9Cert0190 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 467,
  edges := [(0, 3), (0, 4), (1, 2), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0190_valid : lpqSparseCertificateCheck lpqK7Order9Cert0190 = true := by
  decide +kernel

def lpqK7Order9Cert0191 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 468,
  edges := [(0, 1), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0191_valid : lpqSparseCertificateCheck lpqK7Order9Cert0191 = true := by
  decide +kernel

end Erdos23
