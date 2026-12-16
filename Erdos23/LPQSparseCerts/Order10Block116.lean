module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2784 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7864,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2784_valid : lpqSparseCertificateCheck lpqOrder10Cert2784 = true := by
  decide +kernel

def lpqOrder10Cert2785 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7867,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2785_valid : lpqSparseCertificateCheck lpqOrder10Cert2785 = true := by
  decide +kernel

def lpqOrder10Cert2786 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7868,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(2, 3), (3, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2786_valid : lpqSparseCertificateCheck lpqOrder10Cert2786 = true := by
  decide +kernel

def lpqOrder10Cert2787 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7869,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(20, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2787_valid : lpqSparseCertificateCheck lpqOrder10Cert2787 = true := by
  decide +kernel

def lpqOrder10Cert2788 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7870,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2788_valid : lpqSparseCertificateCheck lpqOrder10Cert2788 = true := by
  decide +kernel

def lpqOrder10Cert2789 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7871,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2789_valid : lpqSparseCertificateCheck lpqOrder10Cert2789 = true := by
  decide +kernel

def lpqOrder10Cert2790 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7877,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2790_valid : lpqSparseCertificateCheck lpqOrder10Cert2790 = true := by
  decide +kernel

def lpqOrder10Cert2791 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7878,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2791_valid : lpqSparseCertificateCheck lpqOrder10Cert2791 = true := by
  decide +kernel

def lpqOrder10Cert2792 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7881,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2792_valid : lpqSparseCertificateCheck lpqOrder10Cert2792 = true := by
  decide +kernel

def lpqOrder10Cert2793 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7883,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2793_valid : lpqSparseCertificateCheck lpqOrder10Cert2793 = true := by
  decide +kernel

def lpqOrder10Cert2794 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7885,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2794_valid : lpqSparseCertificateCheck lpqOrder10Cert2794 = true := by
  decide +kernel

def lpqOrder10Cert2795 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7896,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2795_valid : lpqSparseCertificateCheck lpqOrder10Cert2795 = true := by
  decide +kernel

def lpqOrder10Cert2796 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7898,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2796_valid : lpqSparseCertificateCheck lpqOrder10Cert2796 = true := by
  decide +kernel

def lpqOrder10Cert2797 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7899,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2797_valid : lpqSparseCertificateCheck lpqOrder10Cert2797 = true := by
  decide +kernel

def lpqOrder10Cert2798 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7900,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2798_valid : lpqSparseCertificateCheck lpqOrder10Cert2798 = true := by
  decide +kernel

def lpqOrder10Cert2799 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7902,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2799_valid : lpqSparseCertificateCheck lpqOrder10Cert2799 = true := by
  decide +kernel

def lpqOrder10Cert2800 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7908,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2800_valid : lpqSparseCertificateCheck lpqOrder10Cert2800 = true := by
  decide +kernel

def lpqOrder10Cert2801 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7909,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (2, 4), (5, 6), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (99, ((25 : ℚ) / (2 : ℚ))), (268, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2801_valid : lpqSparseCertificateCheck lpqOrder10Cert2801 = true := by
  decide +kernel

def lpqOrder10Cert2802 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7910,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 6), (5, 8), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(396, ((25 : ℚ) / (1 : ℚ))), (495, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2802_valid : lpqSparseCertificateCheck lpqOrder10Cert2802 = true := by
  decide +kernel

def lpqOrder10Cert2803 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7911,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(256, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2803_valid : lpqSparseCertificateCheck lpqOrder10Cert2803 = true := by
  decide +kernel

def lpqOrder10Cert2804 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7914,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 9)],
  demands := [(0, 7), (1, 7), (1, 9), (2, 7), (2, 9), (3, 6), (3, 8), (4, 6), (4, 8), (5, 6)],
  weights := [25, 49, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(348, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2804_valid : lpqSparseCertificateCheck lpqOrder10Cert2804 = true := by
  decide +kernel

def lpqOrder10Cert2805 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7918,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 2), (2, 3), (2, 4), (5, 6), (5, 7), (5, 9), (6, 8), (7, 8)],
  weights := [25, 49, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ))), (495, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2805_valid : lpqSparseCertificateCheck lpqOrder10Cert2805 = true := by
  decide +kernel

def lpqOrder10Cert2806 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7920,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2806_valid : lpqSparseCertificateCheck lpqOrder10Cert2806 = true := by
  decide +kernel

def lpqOrder10Cert2807 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7921,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8)],
  demands := [(0, 9), (1, 9), (2, 9), (3, 7), (4, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2807_valid : lpqSparseCertificateCheck lpqOrder10Cert2807 = true := by
  decide +kernel

end Erdos23
