module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2664 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7445,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (1, 3), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2664_valid : lpqSparseCertificateCheck lpqOrder10Cert2664 = true := by
  decide +kernel

def lpqOrder10Cert2665 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7448,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (1, 3), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((24 : ℚ) / (1 : ℚ))), (161, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2665_valid : lpqSparseCertificateCheck lpqOrder10Cert2665 = true := by
  decide +kernel

def lpqOrder10Cert2666 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7451,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 1), (4, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2666_valid : lpqSparseCertificateCheck lpqOrder10Cert2666 = true := by
  decide +kernel

def lpqOrder10Cert2667 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7452,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2667_valid : lpqSparseCertificateCheck lpqOrder10Cert2667 = true := by
  decide +kernel

def lpqOrder10Cert2668 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7453,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (1, 4), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2668_valid : lpqSparseCertificateCheck lpqOrder10Cert2668 = true := by
  decide +kernel

def lpqOrder10Cert2669 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7454,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2669_valid : lpqSparseCertificateCheck lpqOrder10Cert2669 = true := by
  decide +kernel

def lpqOrder10Cert2670 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7457,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2670_valid : lpqSparseCertificateCheck lpqOrder10Cert2670 = true := by
  decide +kernel

def lpqOrder10Cert2671 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7458,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2671_valid : lpqSparseCertificateCheck lpqOrder10Cert2671 = true := by
  decide +kernel

def lpqOrder10Cert2672 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7461,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 1), (0, 4), (1, 3), (3, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(297, ((25 : ℚ) / (1 : ℚ))), (495, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2672_valid : lpqSparseCertificateCheck lpqOrder10Cert2672 = true := by
  decide +kernel

def lpqOrder10Cert2673 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7463,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (2, 4), (3, 4), (5, 6), (5, 7), (5, 8), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(231, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2673_valid : lpqSparseCertificateCheck lpqOrder10Cert2673 = true := by
  decide +kernel

def lpqOrder10Cert2674 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7465,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2674_valid : lpqSparseCertificateCheck lpqOrder10Cert2674 = true := by
  decide +kernel

def lpqOrder10Cert2675 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7466,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 9)],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (334, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2675_valid : lpqSparseCertificateCheck lpqOrder10Cert2675 = true := by
  decide +kernel

def lpqOrder10Cert2676 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7467,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9)],
  weights := [25, 49, 49, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2676_valid : lpqSparseCertificateCheck lpqOrder10Cert2676 = true := by
  decide +kernel

def lpqOrder10Cert2677 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7468,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 4), (3, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2677_valid : lpqSparseCertificateCheck lpqOrder10Cert2677 = true := by
  decide +kernel

def lpqOrder10Cert2678 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7469,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 4), (1, 4), (3, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(330, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2678_valid : lpqSparseCertificateCheck lpqOrder10Cert2678 = true := by
  decide +kernel

def lpqOrder10Cert2679 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7470,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 3), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 49, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2679_valid : lpqSparseCertificateCheck lpqOrder10Cert2679 = true := by
  decide +kernel

def lpqOrder10Cert2680 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7471,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(324, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2680_valid : lpqSparseCertificateCheck lpqOrder10Cert2680 = true := by
  decide +kernel

def lpqOrder10Cert2681 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7472,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2681_valid : lpqSparseCertificateCheck lpqOrder10Cert2681 = true := by
  decide +kernel

def lpqOrder10Cert2682 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7473,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2682_valid : lpqSparseCertificateCheck lpqOrder10Cert2682 = true := by
  decide +kernel

def lpqOrder10Cert2683 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7480,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (1, 5), (2, 4), (3, 4), (3, 5), (4, 5), (6, 7), (7, 8)],
  weights := [25, 25, 49, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (68, ((24 : ℚ) / (1 : ℚ))), (70, ((1 : ℚ) / (2 : ℚ))), (342, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2683_valid : lpqSparseCertificateCheck lpqOrder10Cert2683 = true := by
  decide +kernel

def lpqOrder10Cert2684 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7485,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 5), (2, 4), (3, 4), (3, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(343, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2684_valid : lpqSparseCertificateCheck lpqOrder10Cert2684 = true := by
  decide +kernel

def lpqOrder10Cert2685 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7486,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (4, 5), (7, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 25, 25, 25],
  dualCuts := [(413, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2685_valid : lpqSparseCertificateCheck lpqOrder10Cert2685 = true := by
  decide +kernel

def lpqOrder10Cert2686 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7487,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 9), (7, 8), (8, 9)],
  demands := [(2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (70, ((25 : ℚ) / (2 : ℚ))), (334, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2686_valid : lpqSparseCertificateCheck lpqOrder10Cert2686 = true := by
  decide +kernel

def lpqOrder10Cert2687 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7489,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (1, 3), (3, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((24 : ℚ) / (1 : ℚ))), (68, ((24 : ℚ) / (1 : ℚ))), (359, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2687_valid : lpqSparseCertificateCheck lpqOrder10Cert2687 = true := by
  decide +kernel

end Erdos23
