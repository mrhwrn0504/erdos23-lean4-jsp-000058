module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2856 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8035,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (2, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2856_valid : lpqSparseCertificateCheck lpqOrder10Cert2856 = true := by
  decide +kernel

def lpqOrder10Cert2857 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8036,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (5, 6), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2857_valid : lpqSparseCertificateCheck lpqOrder10Cert2857 = true := by
  decide +kernel

def lpqOrder10Cert2858 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8037,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2858_valid : lpqSparseCertificateCheck lpqOrder10Cert2858 = true := by
  decide +kernel

def lpqOrder10Cert2859 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8038,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2859_valid : lpqSparseCertificateCheck lpqOrder10Cert2859 = true := by
  decide +kernel

def lpqOrder10Cert2860 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8039,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 8), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2860_valid : lpqSparseCertificateCheck lpqOrder10Cert2860 = true := by
  decide +kernel

def lpqOrder10Cert2861 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8040,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2861_valid : lpqSparseCertificateCheck lpqOrder10Cert2861 = true := by
  decide +kernel

def lpqOrder10Cert2862 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8050,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 3), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2862_valid : lpqSparseCertificateCheck lpqOrder10Cert2862 = true := by
  decide +kernel

def lpqOrder10Cert2863 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8051,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8)],
  demands := [(0, 2), (2, 3), (3, 8), (4, 7), (4, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(170, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2863_valid : lpqSparseCertificateCheck lpqOrder10Cert2863 = true := by
  decide +kernel

def lpqOrder10Cert2864 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8052,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7)],
  demands := [(0, 2), (1, 4), (2, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(163, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2864_valid : lpqSparseCertificateCheck lpqOrder10Cert2864 = true := by
  decide +kernel

def lpqOrder10Cert2865 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8053,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2865_valid : lpqSparseCertificateCheck lpqOrder10Cert2865 = true := by
  decide +kernel

def lpqOrder10Cert2866 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8054,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (2, 4), (5, 6), (5, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(231, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2866_valid : lpqSparseCertificateCheck lpqOrder10Cert2866 = true := by
  decide +kernel

def lpqOrder10Cert2867 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8055,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7), (5, 8), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(227, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2867_valid : lpqSparseCertificateCheck lpqOrder10Cert2867 = true := by
  decide +kernel

def lpqOrder10Cert2868 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8056,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2868_valid : lpqSparseCertificateCheck lpqOrder10Cert2868 = true := by
  decide +kernel

def lpqOrder10Cert2869 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8057,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 4), (5, 6), (5, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2869_valid : lpqSparseCertificateCheck lpqOrder10Cert2869 = true := by
  decide +kernel

def lpqOrder10Cert2870 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8058,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7), (5, 8), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(231, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2870_valid : lpqSparseCertificateCheck lpqOrder10Cert2870 = true := by
  decide +kernel

def lpqOrder10Cert2871 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8059,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2871_valid : lpqSparseCertificateCheck lpqOrder10Cert2871 = true := by
  decide +kernel

def lpqOrder10Cert2872 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8072,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 3), (2, 5), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2872_valid : lpqSparseCertificateCheck lpqOrder10Cert2872 = true := by
  decide +kernel

def lpqOrder10Cert2873 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8073,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2873_valid : lpqSparseCertificateCheck lpqOrder10Cert2873 = true := by
  decide +kernel

def lpqOrder10Cert2874 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8076,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(1, 4), (2, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2874_valid : lpqSparseCertificateCheck lpqOrder10Cert2874 = true := by
  decide +kernel

def lpqOrder10Cert2875 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8077,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2875_valid : lpqSparseCertificateCheck lpqOrder10Cert2875 = true := by
  decide +kernel

def lpqOrder10Cert2876 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8078,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 2), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(163, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2876_valid : lpqSparseCertificateCheck lpqOrder10Cert2876 = true := by
  decide +kernel

def lpqOrder10Cert2877 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8079,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2877_valid : lpqSparseCertificateCheck lpqOrder10Cert2877 = true := by
  decide +kernel

def lpqOrder10Cert2878 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8084,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(98, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2878_valid : lpqSparseCertificateCheck lpqOrder10Cert2878 = true := by
  decide +kernel

def lpqOrder10Cert2879 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8085,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2879_valid : lpqSparseCertificateCheck lpqOrder10Cert2879 = true := by
  decide +kernel

end Erdos23
