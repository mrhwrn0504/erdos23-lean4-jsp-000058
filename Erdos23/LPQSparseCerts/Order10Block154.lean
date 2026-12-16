module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3696 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10623,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3696_valid : lpqSparseCertificateCheck lpqOrder10Cert3696 = true := by
  decide +kernel

def lpqOrder10Cert3697 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10624,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3697_valid : lpqSparseCertificateCheck lpqOrder10Cert3697 = true := by
  decide +kernel

def lpqOrder10Cert3698 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10625,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 9)],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3698_valid : lpqSparseCertificateCheck lpqOrder10Cert3698 = true := by
  decide +kernel

def lpqOrder10Cert3699 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10626,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3699_valid : lpqSparseCertificateCheck lpqOrder10Cert3699 = true := by
  decide +kernel

def lpqOrder10Cert3700 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10627,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3700_valid : lpqSparseCertificateCheck lpqOrder10Cert3700 = true := by
  decide +kernel

def lpqOrder10Cert3701 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10628,
  edges := [(0, 5), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3701_valid : lpqSparseCertificateCheck lpqOrder10Cert3701 = true := by
  decide +kernel

def lpqOrder10Cert3702 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10629,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3702_valid : lpqSparseCertificateCheck lpqOrder10Cert3702 = true := by
  decide +kernel

def lpqOrder10Cert3703 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10630,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3703_valid : lpqSparseCertificateCheck lpqOrder10Cert3703 = true := by
  decide +kernel

def lpqOrder10Cert3704 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10639,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3704_valid : lpqSparseCertificateCheck lpqOrder10Cert3704 = true := by
  decide +kernel

def lpqOrder10Cert3705 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10640,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3705_valid : lpqSparseCertificateCheck lpqOrder10Cert3705 = true := by
  decide +kernel

def lpqOrder10Cert3706 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10641,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3706_valid : lpqSparseCertificateCheck lpqOrder10Cert3706 = true := by
  decide +kernel

def lpqOrder10Cert3707 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10642,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3707_valid : lpqSparseCertificateCheck lpqOrder10Cert3707 = true := by
  decide +kernel

def lpqOrder10Cert3708 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10643,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3708_valid : lpqSparseCertificateCheck lpqOrder10Cert3708 = true := by
  decide +kernel

def lpqOrder10Cert3709 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10644,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3709_valid : lpqSparseCertificateCheck lpqOrder10Cert3709 = true := by
  decide +kernel

def lpqOrder10Cert3710 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10645,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3710_valid : lpqSparseCertificateCheck lpqOrder10Cert3710 = true := by
  decide +kernel

def lpqOrder10Cert3711 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10646,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3711_valid : lpqSparseCertificateCheck lpqOrder10Cert3711 = true := by
  decide +kernel

def lpqOrder10Cert3712 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10647,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3712_valid : lpqSparseCertificateCheck lpqOrder10Cert3712 = true := by
  decide +kernel

def lpqOrder10Cert3713 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10648,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3713_valid : lpqSparseCertificateCheck lpqOrder10Cert3713 = true := by
  decide +kernel

def lpqOrder10Cert3714 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10755,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3714_valid : lpqSparseCertificateCheck lpqOrder10Cert3714 = true := by
  decide +kernel

def lpqOrder10Cert3715 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10757,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3715_valid : lpqSparseCertificateCheck lpqOrder10Cert3715 = true := by
  decide +kernel

def lpqOrder10Cert3716 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10758,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3716_valid : lpqSparseCertificateCheck lpqOrder10Cert3716 = true := by
  decide +kernel

def lpqOrder10Cert3717 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10759,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3717_valid : lpqSparseCertificateCheck lpqOrder10Cert3717 = true := by
  decide +kernel

def lpqOrder10Cert3718 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10760,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3718_valid : lpqSparseCertificateCheck lpqOrder10Cert3718 = true := by
  decide +kernel

def lpqOrder10Cert3719 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10761,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3719_valid : lpqSparseCertificateCheck lpqOrder10Cert3719 = true := by
  decide +kernel

end Erdos23
