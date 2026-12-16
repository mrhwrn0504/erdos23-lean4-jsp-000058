module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2904 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8194,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (2, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2904_valid : lpqSparseCertificateCheck lpqOrder10Cert2904 = true := by
  decide +kernel

def lpqOrder10Cert2905 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8195,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2905_valid : lpqSparseCertificateCheck lpqOrder10Cert2905 = true := by
  decide +kernel

def lpqOrder10Cert2906 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8196,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2906_valid : lpqSparseCertificateCheck lpqOrder10Cert2906 = true := by
  decide +kernel

def lpqOrder10Cert2907 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8197,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2907_valid : lpqSparseCertificateCheck lpqOrder10Cert2907 = true := by
  decide +kernel

def lpqOrder10Cert2908 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8205,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2908_valid : lpqSparseCertificateCheck lpqOrder10Cert2908 = true := by
  decide +kernel

def lpqOrder10Cert2909 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8206,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (4, 9), (5, 8), (6, 8)],
  demands := [(2, 4), (3, 7), (3, 9), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2909_valid : lpqSparseCertificateCheck lpqOrder10Cert2909 = true := by
  decide +kernel

def lpqOrder10Cert2910 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8207,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7)],
  demands := [(0, 4), (2, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2910_valid : lpqSparseCertificateCheck lpqOrder10Cert2910 = true := by
  decide +kernel

def lpqOrder10Cert2911 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8208,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  demands := [(0, 1), (0, 4), (2, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2911_valid : lpqSparseCertificateCheck lpqOrder10Cert2911 = true := by
  decide +kernel

def lpqOrder10Cert2912 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8209,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2912_valid : lpqSparseCertificateCheck lpqOrder10Cert2912 = true := by
  decide +kernel

def lpqOrder10Cert2913 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8210,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(0, 1), (0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2913_valid : lpqSparseCertificateCheck lpqOrder10Cert2913 = true := by
  decide +kernel

def lpqOrder10Cert2914 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8211,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2914_valid : lpqSparseCertificateCheck lpqOrder10Cert2914 = true := by
  decide +kernel

def lpqOrder10Cert2915 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8212,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2915_valid : lpqSparseCertificateCheck lpqOrder10Cert2915 = true := by
  decide +kernel

def lpqOrder10Cert2916 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8213,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2916_valid : lpqSparseCertificateCheck lpqOrder10Cert2916 = true := by
  decide +kernel

def lpqOrder10Cert2917 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8214,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2917_valid : lpqSparseCertificateCheck lpqOrder10Cert2917 = true := by
  decide +kernel

def lpqOrder10Cert2918 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8215,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2918_valid : lpqSparseCertificateCheck lpqOrder10Cert2918 = true := by
  decide +kernel

def lpqOrder10Cert2919 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8229,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 5), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2919_valid : lpqSparseCertificateCheck lpqOrder10Cert2919 = true := by
  decide +kernel

def lpqOrder10Cert2920 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8230,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2920_valid : lpqSparseCertificateCheck lpqOrder10Cert2920 = true := by
  decide +kernel

def lpqOrder10Cert2921 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8232,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2921_valid : lpqSparseCertificateCheck lpqOrder10Cert2921 = true := by
  decide +kernel

def lpqOrder10Cert2922 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8235,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2922_valid : lpqSparseCertificateCheck lpqOrder10Cert2922 = true := by
  decide +kernel

def lpqOrder10Cert2923 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8236,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2923_valid : lpqSparseCertificateCheck lpqOrder10Cert2923 = true := by
  decide +kernel

def lpqOrder10Cert2924 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8240,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(2, 4), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(423, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2924_valid : lpqSparseCertificateCheck lpqOrder10Cert2924 = true := by
  decide +kernel

def lpqOrder10Cert2925 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8241,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 2), (2, 3), (2, 4), (5, 6), (5, 7), (5, 9), (6, 8)],
  weights := [25, 49, 25, 25, 49, 25, 25, 25],
  dualCuts := [(34, ((49 : ℚ) / (2 : ℚ))), (461, ((1 : ℚ) / (2 : ℚ))), (495, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2925_valid : lpqSparseCertificateCheck lpqOrder10Cert2925 = true := by
  decide +kernel

def lpqOrder10Cert2926 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8242,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2926_valid : lpqSparseCertificateCheck lpqOrder10Cert2926 = true := by
  decide +kernel

def lpqOrder10Cert2927 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8243,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2927_valid : lpqSparseCertificateCheck lpqOrder10Cert2927 = true := by
  decide +kernel

end Erdos23
