-- IEEE 1076-2008 8.4: an integer is not an index of an array indexed
-- by an enumeration type
entity enum_index_integer is
  port(y : out bit);
end;
architecture rtl of enum_index_integer is
  type color is (red, green, blue);
  type flags is array (color) of bit;
  constant f : flags := "101";
begin
  y <= f(1);
end;
