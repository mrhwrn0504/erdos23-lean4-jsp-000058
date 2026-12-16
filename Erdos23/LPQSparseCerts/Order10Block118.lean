module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2832 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7972,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2832_valid : lpqSparseCertificateCheck lpqOrder10Cert2832 = true := by
  decide +kernel

def lpqOrder10Cert2833 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7973,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2833_valid : lpqSparseCertificateCheck lpqOrder10Cert2833 = true := by
  decide +kernel

def lpqOrder10Cert2834 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7974,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(2, 4), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (34, ((25 : ℚ) / (2 : ℚ))), (72, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2834_valid : lpqSparseCertificateCheck lpqOrder10Cert2834 = true := by
  decide +kernel

def lpqOrder10Cert2835 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7975,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2835_valid : lpqSparseCertificateCheck lpqOrder10Cert2835 = true := by
  decide +kernel

def lpqOrder10Cert2836 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7976,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2836_valid : lpqSparseCertificateCheck lpqOrder10Cert2836 = true := by
  decide +kernel

def lpqOrder10Cert2837 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7986,
  edges := [(0, 5), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2837_valid : lpqSparseCertificateCheck lpqOrder10Cert2837 = true := by
  decide +kernel

def lpqOrder10Cert2838 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7988,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2838_valid : lpqSparseCertificateCheck lpqOrder10Cert2838 = true := by
  decide +kernel

def lpqOrder10Cert2839 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7999,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (12, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2839_valid : lpqSparseCertificateCheck lpqOrder10Cert2839 = true := by
  decide +kernel

def lpqOrder10Cert2840 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8003,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (2, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2840_valid : lpqSparseCertificateCheck lpqOrder10Cert2840 = true := by
  decide +kernel

def lpqOrder10Cert2841 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8004,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2841_valid : lpqSparseCertificateCheck lpqOrder10Cert2841 = true := by
  decide +kernel

def lpqOrder10Cert2842 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8006,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2842_valid : lpqSparseCertificateCheck lpqOrder10Cert2842 = true := by
  decide +kernel

def lpqOrder10Cert2843 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8007,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (2, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2843_valid : lpqSparseCertificateCheck lpqOrder10Cert2843 = true := by
  decide +kernel

def lpqOrder10Cert2844 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8008,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2844_valid : lpqSparseCertificateCheck lpqOrder10Cert2844 = true := by
  decide +kernel

def lpqOrder10Cert2845 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8013,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ))), (5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2845_valid : lpqSparseCertificateCheck lpqOrder10Cert2845 = true := by
  decide +kernel

def lpqOrder10Cert2846 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8014,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(1, 2), (1, 3), (1, 9), (4, 6), (4, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2846_valid : lpqSparseCertificateCheck lpqOrder10Cert2846 = true := by
  decide +kernel

def lpqOrder10Cert2847 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8016,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2847_valid : lpqSparseCertificateCheck lpqOrder10Cert2847 = true := by
  decide +kernel

def lpqOrder10Cert2848 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8018,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2848_valid : lpqSparseCertificateCheck lpqOrder10Cert2848 = true := by
  decide +kernel

def lpqOrder10Cert2849 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8022,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2849_valid : lpqSparseCertificateCheck lpqOrder10Cert2849 = true := by
  decide +kernel

def lpqOrder10Cert2850 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8023,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2850_valid : lpqSparseCertificateCheck lpqOrder10Cert2850 = true := by
  decide +kernel

def lpqOrder10Cert2851 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8024,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8)],
  demands := [(0, 3), (3, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2851_valid : lpqSparseCertificateCheck lpqOrder10Cert2851 = true := by
  decide +kernel

def lpqOrder10Cert2852 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8025,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (2, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2852_valid : lpqSparseCertificateCheck lpqOrder10Cert2852 = true := by
  decide +kernel

def lpqOrder10Cert2853 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8026,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 8), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2853_valid : lpqSparseCertificateCheck lpqOrder10Cert2853 = true := by
  decide +kernel

def lpqOrder10Cert2854 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8027,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2854_valid : lpqSparseCertificateCheck lpqOrder10Cert2854 = true := by
  decide +kernel

def lpqOrder10Cert2855 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8034,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2855_valid : lpqSparseCertificateCheck lpqOrder10Cert2855 = true := by
  decide +kernel

end Erdos23
