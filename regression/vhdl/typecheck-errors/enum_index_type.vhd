-- IEEE 1076-2008 8.4: the index of an indexed name is of the index
-- type of the array
entity enum_index_type is
  port(y : out bit);
end;
architecture rtl of enum_index_type is
  type color is (red, green, blue);
  type shape is (circle, square);
  type flags is array (color) of bit;
  constant f : flags := "101";
begin
  y <= f(square);
end;
