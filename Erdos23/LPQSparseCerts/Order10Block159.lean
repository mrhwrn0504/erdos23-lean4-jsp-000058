module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3816 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10865,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 8), (2, 9), (3, 5), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3816_valid : lpqSparseCertificateCheck lpqOrder10Cert3816 = true := by
  decide +kernel

def lpqOrder10Cert3817 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10866,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3817_valid : lpqSparseCertificateCheck lpqOrder10Cert3817 = true := by
  decide +kernel

def lpqOrder10Cert3818 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10867,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3818_valid : lpqSparseCertificateCheck lpqOrder10Cert3818 = true := by
  decide +kernel

def lpqOrder10Cert3819 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10868,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3819_valid : lpqSparseCertificateCheck lpqOrder10Cert3819 = true := by
  decide +kernel

def lpqOrder10Cert3820 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10869,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3820_valid : lpqSparseCertificateCheck lpqOrder10Cert3820 = true := by
  decide +kernel

def lpqOrder10Cert3821 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10872,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3821_valid : lpqSparseCertificateCheck lpqOrder10Cert3821 = true := by
  decide +kernel

def lpqOrder10Cert3822 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10874,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3822_valid : lpqSparseCertificateCheck lpqOrder10Cert3822 = true := by
  decide +kernel

def lpqOrder10Cert3823 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10898,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3823_valid : lpqSparseCertificateCheck lpqOrder10Cert3823 = true := by
  decide +kernel

def lpqOrder10Cert3824 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10901,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3824_valid : lpqSparseCertificateCheck lpqOrder10Cert3824 = true := by
  decide +kernel

def lpqOrder10Cert3825 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10902,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3825_valid : lpqSparseCertificateCheck lpqOrder10Cert3825 = true := by
  decide +kernel

def lpqOrder10Cert3826 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10903,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3826_valid : lpqSparseCertificateCheck lpqOrder10Cert3826 = true := by
  decide +kernel

def lpqOrder10Cert3827 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10905,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((24 : ℚ) / (1 : ℚ))), (8, ((1 : ℚ) / (2 : ℚ))), (16, ((1 : ℚ) / (2 : ℚ))), (68, ((24 : ℚ) / (1 : ℚ))), (206, ((1 : ℚ) / (2 : ℚ))), (342, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [(7, ((23 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3827_valid : lpqSparseCertificateCheck lpqOrder10Cert3827 = true := by
  decide +kernel

def lpqOrder10Cert3828 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10906,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (3, 7), (4, 9), (6, 8), (7, 8), (8, 9)],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (4 : ℚ))), (4, ((25 : ℚ) / (4 : ℚ))), (8, ((25 : ℚ) / (4 : ℚ))), (16, ((25 : ℚ) / (4 : ℚ))), (18, ((25 : ℚ) / (4 : ℚ))), (20, ((25 : ℚ) / (4 : ℚ))), (24, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3828_valid : lpqSparseCertificateCheck lpqOrder10Cert3828 = true := by
  decide +kernel

def lpqOrder10Cert3829 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10909,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 1), (0, 4), (2, 4), (3, 4), (5, 6), (5, 7), (5, 9), (8, 9)],
  weights := [25, 49, 25, 25, 25, 25, 49, 25],
  dualCuts := [(264, ((24 : ℚ) / (1 : ℚ))), (361, ((1 : ℚ) / (1 : ℚ))), (495, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3829_valid : lpqSparseCertificateCheck lpqOrder10Cert3829 = true := by
  decide +kernel

def lpqOrder10Cert3830 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10912,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 1), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3830_valid : lpqSparseCertificateCheck lpqOrder10Cert3830 = true := by
  decide +kernel

def lpqOrder10Cert3831 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10913,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 4), (2, 4), (3, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3831_valid : lpqSparseCertificateCheck lpqOrder10Cert3831 = true := by
  decide +kernel

def lpqOrder10Cert3832 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10915,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3832_valid : lpqSparseCertificateCheck lpqOrder10Cert3832 = true := by
  decide +kernel

def lpqOrder10Cert3833 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10916,
  edges := [(0, 4), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 9), (7, 9), (8, 9)],
  demands := [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3833_valid : lpqSparseCertificateCheck lpqOrder10Cert3833 = true := by
  decide +kernel

def lpqOrder10Cert3834 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10920,
  edges := [(0, 4), (0, 7), (1, 5), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8), (6, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3834_valid : lpqSparseCertificateCheck lpqOrder10Cert3834 = true := by
  decide +kernel

def lpqOrder10Cert3835 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10921,
  edges := [(0, 4), (0, 7), (1, 5), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8), (6, 8), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3835_valid : lpqSparseCertificateCheck lpqOrder10Cert3835 = true := by
  decide +kernel

def lpqOrder10Cert3836 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10922,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(1, 3), (1, 5), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (20, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3836_valid : lpqSparseCertificateCheck lpqOrder10Cert3836 = true := by
  decide +kernel

def lpqOrder10Cert3837 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10932,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3837_valid : lpqSparseCertificateCheck lpqOrder10Cert3837 = true := by
  decide +kernel

def lpqOrder10Cert3838 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10934,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 4), (3, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3838_valid : lpqSparseCertificateCheck lpqOrder10Cert3838 = true := by
  decide +kernel

def lpqOrder10Cert3839 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10935,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9)],
  demands := [(2, 4), (3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3839_valid : lpqSparseCertificateCheck lpqOrder10Cert3839 = true := by
  decide +kernel

end Erdos23
