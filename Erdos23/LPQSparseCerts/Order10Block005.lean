module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0120 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 500,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0120_valid : lpqSparseCertificateCheck lpqOrder10Cert0120 = true := by
  decide +kernel

def lpqOrder10Cert0121 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 501,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (12, ((25 : ℚ) / (2 : ℚ))), (306, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0121_valid : lpqSparseCertificateCheck lpqOrder10Cert0121 = true := by
  decide +kernel

def lpqOrder10Cert0122 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 502,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 3), (1, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(305, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0122_valid : lpqSparseCertificateCheck lpqOrder10Cert0122 = true := by
  decide +kernel

def lpqOrder10Cert0123 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 503,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 3), (1, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0123_valid : lpqSparseCertificateCheck lpqOrder10Cert0123 = true := by
  decide +kernel

def lpqOrder10Cert0124 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 504,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0124_valid : lpqSparseCertificateCheck lpqOrder10Cert0124 = true := by
  decide +kernel

def lpqOrder10Cert0125 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 505,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (48, ((25 : ℚ) / (2 : ℚ))), (446, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0125_valid : lpqSparseCertificateCheck lpqOrder10Cert0125 = true := by
  decide +kernel

def lpqOrder10Cert0126 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 506,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0126_valid : lpqSparseCertificateCheck lpqOrder10Cert0126 = true := by
  decide +kernel

def lpqOrder10Cert0127 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 507,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(446, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0127_valid : lpqSparseCertificateCheck lpqOrder10Cert0127 = true := by
  decide +kernel

def lpqOrder10Cert0128 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 508,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0128_valid : lpqSparseCertificateCheck lpqOrder10Cert0128 = true := by
  decide +kernel

def lpqOrder10Cert0129 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 509,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0129_valid : lpqSparseCertificateCheck lpqOrder10Cert0129 = true := by
  decide +kernel

def lpqOrder10Cert0130 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 510,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0130_valid : lpqSparseCertificateCheck lpqOrder10Cert0130 = true := by
  decide +kernel

def lpqOrder10Cert0131 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 517,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0131_valid : lpqSparseCertificateCheck lpqOrder10Cert0131 = true := by
  decide +kernel

def lpqOrder10Cert0132 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 518,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0132_valid : lpqSparseCertificateCheck lpqOrder10Cert0132 = true := by
  decide +kernel

def lpqOrder10Cert0133 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 519,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0133_valid : lpqSparseCertificateCheck lpqOrder10Cert0133 = true := by
  decide +kernel

def lpqOrder10Cert0134 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 520,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0134_valid : lpqSparseCertificateCheck lpqOrder10Cert0134 = true := by
  decide +kernel

def lpqOrder10Cert0135 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 528,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0135_valid : lpqSparseCertificateCheck lpqOrder10Cert0135 = true := by
  decide +kernel

def lpqOrder10Cert0136 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 529,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (4, 5), (4, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(1, ((24 : ℚ) / (1 : ℚ))), (8, ((1 : ℚ) / (2 : ℚ))), (310, ((49 : ℚ) / (2 : ℚ))), (446, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0136_valid : lpqSparseCertificateCheck lpqOrder10Cert0136 = true := by
  decide +kernel

def lpqOrder10Cert0137 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 530,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (4, 5), (4, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(304, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0137_valid : lpqSparseCertificateCheck lpqOrder10Cert0137 = true := by
  decide +kernel

def lpqOrder10Cert0138 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 532,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (5, 6), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0138_valid : lpqSparseCertificateCheck lpqOrder10Cert0138 = true := by
  decide +kernel

def lpqOrder10Cert0139 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 533,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(0, 5), (1, 5), (5, 6), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0139_valid : lpqSparseCertificateCheck lpqOrder10Cert0139 = true := by
  decide +kernel

def lpqOrder10Cert0140 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 535,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0140_valid : lpqSparseCertificateCheck lpqOrder10Cert0140 = true := by
  decide +kernel

def lpqOrder10Cert0141 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 536,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0141_valid : lpqSparseCertificateCheck lpqOrder10Cert0141 = true := by
  decide +kernel

def lpqOrder10Cert0142 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 538,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9), (7, 9)],
  demands := [(0, 8), (1, 8), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0142_valid : lpqSparseCertificateCheck lpqOrder10Cert0142 = true := by
  decide +kernel

def lpqOrder10Cert0143 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 539,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 8), (1, 8)],
  weights := [25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0143_valid : lpqSparseCertificateCheck lpqOrder10Cert0143 = true := by
  decide +kernel

end Erdos23
