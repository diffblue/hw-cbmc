-- IEEE 1076-2008 5.2.1: a value of a subtype with a range constraint
-- must be in the range
entity enum_subtype_value is
end;
architecture rtl of enum_subtype_value is
  type color is (red, green, blue, yellow);
  subtype warm is color range red to green;
  constant w : warm := blue;
begin
end;
