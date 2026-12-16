module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK8Cert0168 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 391,
  edges := [(0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0168_valid : lpqSparseCertificateCheck lpqK8Cert0168 = true := by
  decide +kernel

def lpqK8Cert0169 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 392,
  edges := [(0, 1), (0, 3), (1, 7), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0169_valid : lpqSparseCertificateCheck lpqK8Cert0169 = true := by
  decide +kernel

def lpqK8Cert0170 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 394,
  edges := [(0, 1), (0, 4), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 3), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0170_valid : lpqSparseCertificateCheck lpqK8Cert0170 = true := by
  decide +kernel

def lpqK8Cert0171 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 395,
  edges := [(0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0171_valid : lpqSparseCertificateCheck lpqK8Cert0171 = true := by
  decide +kernel

def lpqK8Cert0172 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 396,
  edges := [(0, 1), (0, 6), (1, 7), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0172_valid : lpqSparseCertificateCheck lpqK8Cert0172 = true := by
  decide +kernel

def lpqK8Cert0173 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 397,
  edges := [(0, 1), (0, 2), (1, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0173_valid : lpqSparseCertificateCheck lpqK8Cert0173 = true := by
  decide +kernel

def lpqK8Cert0174 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 398,
  edges := [(0, 1), (0, 2), (1, 3), (1, 7), (2, 4), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0174_valid : lpqSparseCertificateCheck lpqK8Cert0174 = true := by
  decide +kernel

def lpqK8Cert0175 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 399,
  edges := [(0, 1), (0, 5), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0175_valid : lpqSparseCertificateCheck lpqK8Cert0175 = true := by
  decide +kernel

def lpqK8Cert0176 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 400,
  edges := [(0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0176_valid : lpqSparseCertificateCheck lpqK8Cert0176 = true := by
  decide +kernel

def lpqK8Cert0177 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 402,
  edges := [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0177_valid : lpqSparseCertificateCheck lpqK8Cert0177 = true := by
  decide +kernel

def lpqK8Cert0178 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 403,
  edges := [(0, 1), (0, 2), (0, 6), (1, 3), (1, 7), (2, 4), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0178_valid : lpqSparseCertificateCheck lpqK8Cert0178 = true := by
  decide +kernel

def lpqK8Cert0179 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 404,
  edges := [(0, 1), (0, 4), (0, 5), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0179_valid : lpqSparseCertificateCheck lpqK8Cert0179 = true := by
  decide +kernel

def lpqK8Cert0180 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 405,
  edges := [(0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0180_valid : lpqSparseCertificateCheck lpqK8Cert0180 = true := by
  decide +kernel

def lpqK8Cert0181 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 406,
  edges := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0181_valid : lpqSparseCertificateCheck lpqK8Cert0181 = true := by
  decide +kernel

end Erdos23
