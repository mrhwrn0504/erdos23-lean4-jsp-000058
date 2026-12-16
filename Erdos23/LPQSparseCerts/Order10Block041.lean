module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0984 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2884,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(445, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0984_valid : lpqSparseCertificateCheck lpqOrder10Cert0984 = true := by
  decide +kernel

def lpqOrder10Cert0985 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2885,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0985_valid : lpqSparseCertificateCheck lpqOrder10Cert0985 = true := by
  decide +kernel

def lpqOrder10Cert0986 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2897,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(71, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0986_valid : lpqSparseCertificateCheck lpqOrder10Cert0986 = true := by
  decide +kernel

def lpqOrder10Cert0987 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2903,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0987_valid : lpqSparseCertificateCheck lpqOrder10Cert0987 = true := by
  decide +kernel

def lpqOrder10Cert0988 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2904,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0988_valid : lpqSparseCertificateCheck lpqOrder10Cert0988 = true := by
  decide +kernel

def lpqOrder10Cert0989 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2905,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0989_valid : lpqSparseCertificateCheck lpqOrder10Cert0989 = true := by
  decide +kernel

def lpqOrder10Cert0990 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2906,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0990_valid : lpqSparseCertificateCheck lpqOrder10Cert0990 = true := by
  decide +kernel

def lpqOrder10Cert0991 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2907,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 2), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(274, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0991_valid : lpqSparseCertificateCheck lpqOrder10Cert0991 = true := by
  decide +kernel

def lpqOrder10Cert0992 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2908,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0992_valid : lpqSparseCertificateCheck lpqOrder10Cert0992 = true := by
  decide +kernel

def lpqOrder10Cert0993 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2909,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0993_valid : lpqSparseCertificateCheck lpqOrder10Cert0993 = true := by
  decide +kernel

def lpqOrder10Cert0994 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2910,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0994_valid : lpqSparseCertificateCheck lpqOrder10Cert0994 = true := by
  decide +kernel

def lpqOrder10Cert0995 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2920,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (415, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0995_valid : lpqSparseCertificateCheck lpqOrder10Cert0995 = true := by
  decide +kernel

def lpqOrder10Cert0996 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2921,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0996_valid : lpqSparseCertificateCheck lpqOrder10Cert0996 = true := by
  decide +kernel

def lpqOrder10Cert0997 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2922,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0997_valid : lpqSparseCertificateCheck lpqOrder10Cert0997 = true := by
  decide +kernel

def lpqOrder10Cert0998 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2923,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(511, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0998_valid : lpqSparseCertificateCheck lpqOrder10Cert0998 = true := by
  decide +kernel

def lpqOrder10Cert0999 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2924,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0999_valid : lpqSparseCertificateCheck lpqOrder10Cert0999 = true := by
  decide +kernel

def lpqOrder10Cert1000 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2928,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1000_valid : lpqSparseCertificateCheck lpqOrder10Cert1000 = true := by
  decide +kernel

def lpqOrder10Cert1001 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2929,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1001_valid : lpqSparseCertificateCheck lpqOrder10Cert1001 = true := by
  decide +kernel

def lpqOrder10Cert1002 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2930,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1002_valid : lpqSparseCertificateCheck lpqOrder10Cert1002 = true := by
  decide +kernel

def lpqOrder10Cert1003 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2932,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 49, 49, 25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1003_valid : lpqSparseCertificateCheck lpqOrder10Cert1003 = true := by
  decide +kernel

def lpqOrder10Cert1004 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2933,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1004_valid : lpqSparseCertificateCheck lpqOrder10Cert1004 = true := by
  decide +kernel

def lpqOrder10Cert1005 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2934,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 8), (7, 9)],
  weights := [25, 25, 49, 25, 25, 49, 49, 81, 25, 25, 49],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (412, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((7 : ℚ) / (1 : ℚ)))],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1005_valid : lpqSparseCertificateCheck lpqOrder10Cert1005 = true := by
  decide +kernel

def lpqOrder10Cert1006 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2935,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (33, ((1 : ℚ) / (2 : ℚ))), (66, ((24 : ℚ) / (1 : ℚ))), (284, ((24 : ℚ) / (1 : ℚ))), (413, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((149 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1006_valid : lpqSparseCertificateCheck lpqOrder10Cert1006 = true := by
  decide +kernel

def lpqOrder10Cert1007 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2936,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 5), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1007_valid : lpqSparseCertificateCheck lpqOrder10Cert1007 = true := by
  decide +kernel

end Erdos23
