module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2880 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8086,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (7, 8), (8, 9)],
  demands := [(0, 6), (3, 6), (4, 6)],
  weights := [25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2880_valid : lpqSparseCertificateCheck lpqOrder10Cert2880 = true := by
  decide +kernel

def lpqOrder10Cert2881 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8087,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2881_valid : lpqSparseCertificateCheck lpqOrder10Cert2881 = true := by
  decide +kernel

def lpqOrder10Cert2882 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8088,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2882_valid : lpqSparseCertificateCheck lpqOrder10Cert2882 = true := by
  decide +kernel

def lpqOrder10Cert2883 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8091,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2883_valid : lpqSparseCertificateCheck lpqOrder10Cert2883 = true := by
  decide +kernel

def lpqOrder10Cert2884 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8092,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2884_valid : lpqSparseCertificateCheck lpqOrder10Cert2884 = true := by
  decide +kernel

def lpqOrder10Cert2885 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8093,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 2), (5, 6), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2885_valid : lpqSparseCertificateCheck lpqOrder10Cert2885 = true := by
  decide +kernel

def lpqOrder10Cert2886 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8094,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2886_valid : lpqSparseCertificateCheck lpqOrder10Cert2886 = true := by
  decide +kernel

def lpqOrder10Cert2887 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8100,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2887_valid : lpqSparseCertificateCheck lpqOrder10Cert2887 = true := by
  decide +kernel

def lpqOrder10Cert2888 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8106,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (5, 7)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(92, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2888_valid : lpqSparseCertificateCheck lpqOrder10Cert2888 = true := by
  decide +kernel

def lpqOrder10Cert2889 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8110,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2889_valid : lpqSparseCertificateCheck lpqOrder10Cert2889 = true := by
  decide +kernel

def lpqOrder10Cert2890 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8111,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8)],
  demands := [(0, 8), (1, 9), (2, 9), (3, 7), (4, 7), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2890_valid : lpqSparseCertificateCheck lpqOrder10Cert2890 = true := by
  decide +kernel

def lpqOrder10Cert2891 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8112,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8)],
  demands := [(1, 9), (2, 9), (3, 7), (4, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2891_valid : lpqSparseCertificateCheck lpqOrder10Cert2891 = true := by
  decide +kernel

def lpqOrder10Cert2892 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8115,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(156, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2892_valid : lpqSparseCertificateCheck lpqOrder10Cert2892 = true := by
  decide +kernel

def lpqOrder10Cert2893 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8116,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (8, 9)],
  demands := [(0, 6), (1, 7), (2, 7), (3, 6), (4, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2893_valid : lpqSparseCertificateCheck lpqOrder10Cert2893 = true := by
  decide +kernel

def lpqOrder10Cert2894 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8117,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2894_valid : lpqSparseCertificateCheck lpqOrder10Cert2894 = true := by
  decide +kernel

def lpqOrder10Cert2895 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8118,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9)],
  demands := [(0, 8), (3, 7), (4, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2895_valid : lpqSparseCertificateCheck lpqOrder10Cert2895 = true := by
  decide +kernel

def lpqOrder10Cert2896 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8119,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8)],
  demands := [(1, 9), (2, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2896_valid : lpqSparseCertificateCheck lpqOrder10Cert2896 = true := by
  decide +kernel

def lpqOrder10Cert2897 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8173,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2897_valid : lpqSparseCertificateCheck lpqOrder10Cert2897 = true := by
  decide +kernel

def lpqOrder10Cert2898 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8174,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2898_valid : lpqSparseCertificateCheck lpqOrder10Cert2898 = true := by
  decide +kernel

def lpqOrder10Cert2899 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8182,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2899_valid : lpqSparseCertificateCheck lpqOrder10Cert2899 = true := by
  decide +kernel

def lpqOrder10Cert2900 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8183,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 4), (3, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2900_valid : lpqSparseCertificateCheck lpqOrder10Cert2900 = true := by
  decide +kernel

def lpqOrder10Cert2901 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8184,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2901_valid : lpqSparseCertificateCheck lpqOrder10Cert2901 = true := by
  decide +kernel

def lpqOrder10Cert2902 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8185,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2902_valid : lpqSparseCertificateCheck lpqOrder10Cert2902 = true := by
  decide +kernel

def lpqOrder10Cert2903 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8193,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2903_valid : lpqSparseCertificateCheck lpqOrder10Cert2903 = true := by
  decide +kernel

end Erdos23
