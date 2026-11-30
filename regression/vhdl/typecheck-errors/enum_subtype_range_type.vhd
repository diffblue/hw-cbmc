-- IEEE 1076-2008 5.2.1: the bounds of a range constraint are of the
-- type of the type mark
entity enum_subtype_range_type is
end;
architecture rtl of enum_subtype_range_type is
  type color is (red, green, blue, yellow);
  subtype s is color range 1 to 2;
begin
end;
