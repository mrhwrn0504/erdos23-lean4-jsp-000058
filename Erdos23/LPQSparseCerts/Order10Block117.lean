module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2808 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7922,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 7), (5, 9)],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(76, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2808_valid : lpqSparseCertificateCheck lpqOrder10Cert2808 = true := by
  decide +kernel

def lpqOrder10Cert2809 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7923,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 7), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (76, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2809_valid : lpqSparseCertificateCheck lpqOrder10Cert2809 = true := by
  decide +kernel

def lpqOrder10Cert2810 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7924,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 9), (4, 9), (7, 9)],
  demands := [(3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2810_valid : lpqSparseCertificateCheck lpqOrder10Cert2810 = true := by
  decide +kernel

def lpqOrder10Cert2811 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7927,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2811_valid : lpqSparseCertificateCheck lpqOrder10Cert2811 = true := by
  decide +kernel

def lpqOrder10Cert2812 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7928,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 9), (8, 9)],
  demands := [(0, 7), (1, 7), (2, 7), (3, 6), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(348, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2812_valid : lpqSparseCertificateCheck lpqOrder10Cert2812 = true := by
  decide +kernel

def lpqOrder10Cert2813 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7929,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2813_valid : lpqSparseCertificateCheck lpqOrder10Cert2813 = true := by
  decide +kernel

def lpqOrder10Cert2814 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7930,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2814_valid : lpqSparseCertificateCheck lpqOrder10Cert2814 = true := by
  decide +kernel

def lpqOrder10Cert2815 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7931,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8)],
  demands := [(0, 9), (1, 9), (2, 9)],
  weights := [25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2815_valid : lpqSparseCertificateCheck lpqOrder10Cert2815 = true := by
  decide +kernel

def lpqOrder10Cert2816 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7932,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2816_valid : lpqSparseCertificateCheck lpqOrder10Cert2816 = true := by
  decide +kernel

def lpqOrder10Cert2817 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7933,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (0, 4), (1, 4), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(33, ((49 : ℚ) / (2 : ℚ))), (462, ((1 : ℚ) / (2 : ℚ))), (495, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2817_valid : lpqSparseCertificateCheck lpqOrder10Cert2817 = true := by
  decide +kernel

def lpqOrder10Cert2818 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7934,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  demands := [(0, 2), (0, 4), (1, 4), (2, 4), (5, 6), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(72, ((25 : ℚ) / (2 : ℚ))), (291, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2818_valid : lpqSparseCertificateCheck lpqOrder10Cert2818 = true := by
  decide +kernel

def lpqOrder10Cert2819 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7935,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2819_valid : lpqSparseCertificateCheck lpqOrder10Cert2819 = true := by
  decide +kernel

def lpqOrder10Cert2820 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7936,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (34, ((25 : ℚ) / (2 : ℚ))), (260, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2820_valid : lpqSparseCertificateCheck lpqOrder10Cert2820 = true := by
  decide +kernel

def lpqOrder10Cert2821 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7937,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 4), (5, 6), (5, 8), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2821_valid : lpqSparseCertificateCheck lpqOrder10Cert2821 = true := by
  decide +kernel

def lpqOrder10Cert2822 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7938,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2822_valid : lpqSparseCertificateCheck lpqOrder10Cert2822 = true := by
  decide +kernel

def lpqOrder10Cert2823 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7950,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (24, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2823_valid : lpqSparseCertificateCheck lpqOrder10Cert2823 = true := by
  decide +kernel

def lpqOrder10Cert2824 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7953,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 5), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (20, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2824_valid : lpqSparseCertificateCheck lpqOrder10Cert2824 = true := by
  decide +kernel

def lpqOrder10Cert2825 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7954,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 3), (3, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 49, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(68, ((49 : ℚ) / (2 : ℚ))), (459, ((1 : ℚ) / (2 : ℚ))), (463, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2825_valid : lpqSparseCertificateCheck lpqOrder10Cert2825 = true := by
  decide +kernel

def lpqOrder10Cert2826 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7956,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(231, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2826_valid : lpqSparseCertificateCheck lpqOrder10Cert2826 = true := by
  decide +kernel

def lpqOrder10Cert2827 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7958,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2827_valid : lpqSparseCertificateCheck lpqOrder10Cert2827 = true := by
  decide +kernel

def lpqOrder10Cert2828 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7960,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 4), (5, 6), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2828_valid : lpqSparseCertificateCheck lpqOrder10Cert2828 = true := by
  decide +kernel

def lpqOrder10Cert2829 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7962,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2829_valid : lpqSparseCertificateCheck lpqOrder10Cert2829 = true := by
  decide +kernel

def lpqOrder10Cert2830 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7969,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (33, ((25 : ℚ) / (2 : ℚ))), (49, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2830_valid : lpqSparseCertificateCheck lpqOrder10Cert2830 = true := by
  decide +kernel

def lpqOrder10Cert2831 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7971,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2831_valid : lpqSparseCertificateCheck lpqOrder10Cert2831 = true := by
  decide +kernel

end Erdos23
