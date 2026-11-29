-- IEEE 1076-2008 5.2.1: the range of a subtype must be within the
-- range of the type mark
entity enum_subtype_outside is
end;
architecture rtl of enum_subtype_outside is
  type color is (red, green, blue, yellow);
  subtype warm is color range red to green;
  subtype s is warm range green to blue;
begin
end;
