module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0168 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 584,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0168_valid : lpqSparseCertificateCheck lpqOrder10Cert0168 = true := by
  decide +kernel

def lpqOrder10Cert0169 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 594,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(2, 9), (3, 9), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0169_valid : lpqSparseCertificateCheck lpqOrder10Cert0169 = true := by
  decide +kernel

def lpqOrder10Cert0170 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 597,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8), (6, 9), (7, 9)],
  demands := [(0, 8), (1, 8), (4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(152, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0170_valid : lpqSparseCertificateCheck lpqOrder10Cert0170 = true := by
  decide +kernel

def lpqOrder10Cert0171 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 600,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 9)],
  demands := [(0, 8), (1, 8), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0171_valid : lpqSparseCertificateCheck lpqOrder10Cert0171 = true := by
  decide +kernel

def lpqOrder10Cert0172 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 604,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9), (7, 8), (7, 9)],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0172_valid : lpqSparseCertificateCheck lpqOrder10Cert0172 = true := by
  decide +kernel

def lpqOrder10Cert0173 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 605,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0173_valid : lpqSparseCertificateCheck lpqOrder10Cert0173 = true := by
  decide +kernel

def lpqOrder10Cert0174 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 606,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0174_valid : lpqSparseCertificateCheck lpqOrder10Cert0174 = true := by
  decide +kernel

def lpqOrder10Cert0175 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 613,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  demands := [(0, 8), (1, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0175_valid : lpqSparseCertificateCheck lpqOrder10Cert0175 = true := by
  decide +kernel

def lpqOrder10Cert0176 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 617,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9), (7, 8), (7, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0176_valid : lpqSparseCertificateCheck lpqOrder10Cert0176 = true := by
  decide +kernel

def lpqOrder10Cert0177 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 618,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0177_valid : lpqSparseCertificateCheck lpqOrder10Cert0177 = true := by
  decide +kernel

def lpqOrder10Cert0178 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 622,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0178_valid : lpqSparseCertificateCheck lpqOrder10Cert0178 = true := by
  decide +kernel

def lpqOrder10Cert0179 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 632,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0179_valid : lpqSparseCertificateCheck lpqOrder10Cert0179 = true := by
  decide +kernel

def lpqOrder10Cert0180 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 633,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0180_valid : lpqSparseCertificateCheck lpqOrder10Cert0180 = true := by
  decide +kernel

def lpqOrder10Cert0181 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 634,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0181_valid : lpqSparseCertificateCheck lpqOrder10Cert0181 = true := by
  decide +kernel

def lpqOrder10Cert0182 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 635,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(3, 8), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0182_valid : lpqSparseCertificateCheck lpqOrder10Cert0182 = true := by
  decide +kernel

def lpqOrder10Cert0183 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 638,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0183_valid : lpqSparseCertificateCheck lpqOrder10Cert0183 = true := by
  decide +kernel

def lpqOrder10Cert0184 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 650,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0184_valid : lpqSparseCertificateCheck lpqOrder10Cert0184 = true := by
  decide +kernel

def lpqOrder10Cert0185 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 651,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (4, ((25 : ℚ) / (2 : ℚ))), (6, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0185_valid : lpqSparseCertificateCheck lpqOrder10Cert0185 = true := by
  decide +kernel

def lpqOrder10Cert0186 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 652,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 3), (3, 4), (3, 5), (3, 6), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 49, 49, 49, 25],
  dualCuts := [(314, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0186_valid : lpqSparseCertificateCheck lpqOrder10Cert0186 = true := by
  decide +kernel

def lpqOrder10Cert0187 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 653,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 4), (1, 5), (1, 6), (2, 3), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(133, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0187_valid : lpqSparseCertificateCheck lpqOrder10Cert0187 = true := by
  decide +kernel

def lpqOrder10Cert0188 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 654,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 3), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0188_valid : lpqSparseCertificateCheck lpqOrder10Cert0188 = true := by
  decide +kernel

def lpqOrder10Cert0189 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 655,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0189_valid : lpqSparseCertificateCheck lpqOrder10Cert0189 = true := by
  decide +kernel

def lpqOrder10Cert0190 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 656,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0190_valid : lpqSparseCertificateCheck lpqOrder10Cert0190 = true := by
  decide +kernel

def lpqOrder10Cert0191 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 657,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0191_valid : lpqSparseCertificateCheck lpqOrder10Cert0191 = true := by
  decide +kernel

end Erdos23
