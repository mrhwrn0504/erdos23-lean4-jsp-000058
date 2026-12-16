module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3912 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11239,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3912_valid : lpqSparseCertificateCheck lpqOrder10Cert3912 = true := by
  decide +kernel

def lpqOrder10Cert3913 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11240,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3913_valid : lpqSparseCertificateCheck lpqOrder10Cert3913 = true := by
  decide +kernel

def lpqOrder10Cert3914 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11285,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (5, 9)],
  demands := [(1, 4), (2, 4), (2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (24, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3914_valid : lpqSparseCertificateCheck lpqOrder10Cert3914 = true := by
  decide +kernel

def lpqOrder10Cert3915 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11292,
  edges := [(0, 5), (0, 7), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8)],
  demands := [(0, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3915_valid : lpqSparseCertificateCheck lpqOrder10Cert3915 = true := by
  decide +kernel

def lpqOrder10Cert3916 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11295,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(2, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3916_valid : lpqSparseCertificateCheck lpqOrder10Cert3916 = true := by
  decide +kernel

def lpqOrder10Cert3917 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11296,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3917_valid : lpqSparseCertificateCheck lpqOrder10Cert3917 = true := by
  decide +kernel

def lpqOrder10Cert3918 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11298,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 4), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(81, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3918_valid : lpqSparseCertificateCheck lpqOrder10Cert3918 = true := by
  decide +kernel

def lpqOrder10Cert3919 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11299,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3919_valid : lpqSparseCertificateCheck lpqOrder10Cert3919 = true := by
  decide +kernel

def lpqOrder10Cert3920 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11300,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3920_valid : lpqSparseCertificateCheck lpqOrder10Cert3920 = true := by
  decide +kernel

def lpqOrder10Cert3921 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11301,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3921_valid : lpqSparseCertificateCheck lpqOrder10Cert3921 = true := by
  decide +kernel

def lpqOrder10Cert3922 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11302,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3922_valid : lpqSparseCertificateCheck lpqOrder10Cert3922 = true := by
  decide +kernel

def lpqOrder10Cert3923 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11303,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 3), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3923_valid : lpqSparseCertificateCheck lpqOrder10Cert3923 = true := by
  decide +kernel

def lpqOrder10Cert3924 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11315,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(0, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(72, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3924_valid : lpqSparseCertificateCheck lpqOrder10Cert3924 = true := by
  decide +kernel

def lpqOrder10Cert3925 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11316,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(1, 2), (2, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(205, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3925_valid : lpqSparseCertificateCheck lpqOrder10Cert3925 = true := by
  decide +kernel

def lpqOrder10Cert3926 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11318,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3926_valid : lpqSparseCertificateCheck lpqOrder10Cert3926 = true := by
  decide +kernel

def lpqOrder10Cert3927 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11319,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3927_valid : lpqSparseCertificateCheck lpqOrder10Cert3927 = true := by
  decide +kernel

def lpqOrder10Cert3928 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11320,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3928_valid : lpqSparseCertificateCheck lpqOrder10Cert3928 = true := by
  decide +kernel

def lpqOrder10Cert3929 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11321,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 3), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3929_valid : lpqSparseCertificateCheck lpqOrder10Cert3929 = true := by
  decide +kernel

def lpqOrder10Cert3930 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11324,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3930_valid : lpqSparseCertificateCheck lpqOrder10Cert3930 = true := by
  decide +kernel

def lpqOrder10Cert3931 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11325,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3931_valid : lpqSparseCertificateCheck lpqOrder10Cert3931 = true := by
  decide +kernel

def lpqOrder10Cert3932 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11371,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3932_valid : lpqSparseCertificateCheck lpqOrder10Cert3932 = true := by
  decide +kernel

def lpqOrder10Cert3933 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11377,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(1, 2), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3933_valid : lpqSparseCertificateCheck lpqOrder10Cert3933 = true := by
  decide +kernel

def lpqOrder10Cert3934 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11378,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3934_valid : lpqSparseCertificateCheck lpqOrder10Cert3934 = true := by
  decide +kernel

def lpqOrder10Cert3935 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11379,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3935_valid : lpqSparseCertificateCheck lpqOrder10Cert3935 = true := by
  decide +kernel

end Erdos23
