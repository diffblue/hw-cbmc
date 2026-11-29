-- IEEE 1076-2008 8.4: a static index must be in the index range
entity enum_index_range is
  port(y : out bit);
end;
architecture rtl of enum_index_range is
  type color is (red, green, blue);
  type wflags is array (color range red to green) of bit;
  constant w : wflags := "10";
begin
  y <= w(blue);
end;
