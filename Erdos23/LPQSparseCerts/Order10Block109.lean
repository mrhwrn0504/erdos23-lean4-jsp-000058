module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2616 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7166,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2616_valid : lpqSparseCertificateCheck lpqOrder10Cert2616 = true := by
  decide +kernel

def lpqOrder10Cert2617 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7169,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 8)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2617_valid : lpqSparseCertificateCheck lpqOrder10Cert2617 = true := by
  decide +kernel

def lpqOrder10Cert2618 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7174,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2618_valid : lpqSparseCertificateCheck lpqOrder10Cert2618 = true := by
  decide +kernel

def lpqOrder10Cert2619 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7276,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9)],
  demands := [(1, 2), (1, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7), (6, 8), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (32, ((24 : ℚ) / (1 : ℚ))), (198, ((49 : ℚ) / (2 : ℚ))), (297, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2619_valid : lpqSparseCertificateCheck lpqOrder10Cert2619 = true := by
  decide +kernel

def lpqOrder10Cert2620 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7278,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2620_valid : lpqSparseCertificateCheck lpqOrder10Cert2620 = true := by
  decide +kernel

def lpqOrder10Cert2621 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7280,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2621_valid : lpqSparseCertificateCheck lpqOrder10Cert2621 = true := by
  decide +kernel

def lpqOrder10Cert2622 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7281,
  edges := [(0, 5), (0, 6), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2622_valid : lpqSparseCertificateCheck lpqOrder10Cert2622 = true := by
  decide +kernel

def lpqOrder10Cert2623 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7282,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2623_valid : lpqSparseCertificateCheck lpqOrder10Cert2623 = true := by
  decide +kernel

def lpqOrder10Cert2624 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7289,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (2, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2624_valid : lpqSparseCertificateCheck lpqOrder10Cert2624 = true := by
  decide +kernel

def lpqOrder10Cert2625 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7290,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2625_valid : lpqSparseCertificateCheck lpqOrder10Cert2625 = true := by
  decide +kernel

def lpqOrder10Cert2626 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7298,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(3, 9), (4, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2626_valid : lpqSparseCertificateCheck lpqOrder10Cert2626 = true := by
  decide +kernel

def lpqOrder10Cert2627 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7300,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2627_valid : lpqSparseCertificateCheck lpqOrder10Cert2627 = true := by
  decide +kernel

def lpqOrder10Cert2628 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7304,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2628_valid : lpqSparseCertificateCheck lpqOrder10Cert2628 = true := by
  decide +kernel

def lpqOrder10Cert2629 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7308,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2629_valid : lpqSparseCertificateCheck lpqOrder10Cert2629 = true := by
  decide +kernel

def lpqOrder10Cert2630 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7310,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (99, ((25 : ℚ) / (2 : ℚ))), (256, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2630_valid : lpqSparseCertificateCheck lpqOrder10Cert2630 = true := by
  decide +kernel

def lpqOrder10Cert2631 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7311,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (350, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2631_valid : lpqSparseCertificateCheck lpqOrder10Cert2631 = true := by
  decide +kernel

def lpqOrder10Cert2632 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7313,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 9), (4, 9), (8, 9)],
  demands := [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2632_valid : lpqSparseCertificateCheck lpqOrder10Cert2632 = true := by
  decide +kernel

def lpqOrder10Cert2633 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7314,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8)],
  demands := [(1, 2), (1, 3), (2, 8), (3, 8), (4, 7), (4, 9), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(185, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2633_valid : lpqSparseCertificateCheck lpqOrder10Cert2633 = true := by
  decide +kernel

def lpqOrder10Cert2634 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7315,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 2), (1, 3), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2634_valid : lpqSparseCertificateCheck lpqOrder10Cert2634 = true := by
  decide +kernel

def lpqOrder10Cert2635 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7316,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 6), (3, 8), (4, 7), (4, 9)],
  weights := [25, 25, 25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(169, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2635_valid : lpqSparseCertificateCheck lpqOrder10Cert2635 = true := by
  decide +kernel

def lpqOrder10Cert2636 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7317,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (2, 4), (5, 6), (5, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2636_valid : lpqSparseCertificateCheck lpqOrder10Cert2636 = true := by
  decide +kernel

def lpqOrder10Cert2637 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7318,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2637_valid : lpqSparseCertificateCheck lpqOrder10Cert2637 = true := by
  decide +kernel

def lpqOrder10Cert2638 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7319,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7), (5, 9), (6, 8), (7, 8)],
  weights := [25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (355, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2638_valid : lpqSparseCertificateCheck lpqOrder10Cert2638 = true := by
  decide +kernel

def lpqOrder10Cert2639 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7320,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2639_valid : lpqSparseCertificateCheck lpqOrder10Cert2639 = true := by
  decide +kernel

end Erdos23
