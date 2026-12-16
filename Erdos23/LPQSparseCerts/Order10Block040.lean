module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0960 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2837,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(6, 9), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0960_valid : lpqSparseCertificateCheck lpqOrder10Cert0960 = true := by
  decide +kernel

def lpqOrder10Cert0961 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2842,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (4, 8), (5, 9), (6, 8)],
  demands := [(0, 7), (1, 5), (1, 7), (2, 9), (3, 4), (3, 6), (3, 9), (4, 9), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 49, 25],
  dualCuts := [(68, ((49 : ℚ) / (2 : ℚ))), (239, ((49 : ℚ) / (2 : ℚ))), (340, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0961_valid : lpqSparseCertificateCheck lpqOrder10Cert0961 = true := by
  decide +kernel

def lpqOrder10Cert0962 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2844,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8)],
  demands := [(0, 9), (1, 2), (1, 9), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(1, ((1 : ℚ) / (2 : ℚ))), (2, ((24 : ℚ) / (1 : ℚ))), (412, ((49 : ℚ) / (2 : ℚ))), (445, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0962_valid : lpqSparseCertificateCheck lpqOrder10Cert0962 = true := by
  decide +kernel

def lpqOrder10Cert0963 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2849,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 8), (7, 8)],
  demands := [(0, 9), (1, 2), (1, 9), (2, 9), (4, 5), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0963_valid : lpqSparseCertificateCheck lpqOrder10Cert0963 = true := by
  decide +kernel

def lpqOrder10Cert0964 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2850,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8)],
  demands := [(0, 9), (1, 2), (1, 9), (2, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (256, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0964_valid : lpqSparseCertificateCheck lpqOrder10Cert0964 = true := by
  decide +kernel

def lpqOrder10Cert0965 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2854,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9), (6, 8)],
  demands := [(0, 7), (0, 9), (1, 7), (1, 9), (3, 4), (3, 5), (3, 6), (4, 5), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ))), (342, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0965_valid : lpqSparseCertificateCheck lpqOrder10Cert0965 = true := by
  decide +kernel

def lpqOrder10Cert0966 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2855,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9), (6, 8)],
  demands := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 5), (3, 4), (3, 6), (4, 5), (5, 6), (8, 9)],
  weights := [25, 49, 25, 49, 25, 25, 25, 49, 49, 25],
  dualCuts := [(340, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0966_valid : lpqSparseCertificateCheck lpqOrder10Cert0966 = true := by
  decide +kernel

def lpqOrder10Cert0967 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2856,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9), (6, 8)],
  demands := [(0, 7), (0, 9), (1, 7), (1, 9), (3, 5), (4, 5), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(338, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0967_valid : lpqSparseCertificateCheck lpqOrder10Cert0967 = true := by
  decide +kernel

def lpqOrder10Cert0968 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2857,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(0, 3), (0, 9), (4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0968_valid : lpqSparseCertificateCheck lpqOrder10Cert0968 = true := by
  decide +kernel

def lpqOrder10Cert0969 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2858,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0969_valid : lpqSparseCertificateCheck lpqOrder10Cert0969 = true := by
  decide +kernel

def lpqOrder10Cert0970 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2860,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (4, ((1 : ℚ) / (2 : ℚ))), (67, ((1 : ℚ) / (2 : ℚ))), (199, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0970_valid : lpqSparseCertificateCheck lpqOrder10Cert0970 = true := by
  decide +kernel

def lpqOrder10Cert0971 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2863,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (4, 9), (5, 9), (6, 8), (7, 8), (8, 9)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0971_valid : lpqSparseCertificateCheck lpqOrder10Cert0971 = true := by
  decide +kernel

def lpqOrder10Cert0972 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2872,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (1, 2), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5), (7, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (66, ((1 : ℚ) / (2 : ℚ))), (140, ((49 : ℚ) / (2 : ℚ))), (206, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0972_valid : lpqSparseCertificateCheck lpqOrder10Cert0972 = true := by
  decide +kernel

def lpqOrder10Cert0973 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2873,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0973_valid : lpqSparseCertificateCheck lpqOrder10Cert0973 = true := by
  decide +kernel

def lpqOrder10Cert0974 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2874,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 2), (2, 3), (2, 4), (2, 5), (4, 5), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(8, ((49 : ℚ) / (2 : ℚ))), (66, ((49 : ℚ) / (2 : ℚ))), (74, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0974_valid : lpqSparseCertificateCheck lpqOrder10Cert0974 = true := by
  decide +kernel

def lpqOrder10Cert0975 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2875,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 4), (4, 5), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (173, ((25 : ℚ) / (2 : ℚ))), (413, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0975_valid : lpqSparseCertificateCheck lpqOrder10Cert0975 = true := by
  decide +kernel

def lpqOrder10Cert0976 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2876,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 2), (1, 5), (2, 4), (4, 5), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(137, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0976_valid : lpqSparseCertificateCheck lpqOrder10Cert0976 = true := by
  decide +kernel

def lpqOrder10Cert0977 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2877,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 4), (4, 5), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (140, ((25 : ℚ) / (2 : ℚ))), (413, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0977_valid : lpqSparseCertificateCheck lpqOrder10Cert0977 = true := by
  decide +kernel

def lpqOrder10Cert0978 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2878,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (2, 4), (4, 5), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0978_valid : lpqSparseCertificateCheck lpqOrder10Cert0978 = true := by
  decide +kernel

def lpqOrder10Cert0979 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2879,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0979_valid : lpqSparseCertificateCheck lpqOrder10Cert0979 = true := by
  decide +kernel

def lpqOrder10Cert0980 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2880,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (7, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 25, 25],
  dualCuts := [(413, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0980_valid : lpqSparseCertificateCheck lpqOrder10Cert0980 = true := by
  decide +kernel

def lpqOrder10Cert0981 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2881,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0981_valid : lpqSparseCertificateCheck lpqOrder10Cert0981 = true := by
  decide +kernel

def lpqOrder10Cert0982 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2882,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0982_valid : lpqSparseCertificateCheck lpqOrder10Cert0982 = true := by
  decide +kernel

def lpqOrder10Cert0983 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2883,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 5), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0983_valid : lpqSparseCertificateCheck lpqOrder10Cert0983 = true := by
  decide +kernel

end Erdos23
