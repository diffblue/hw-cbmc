-- IEEE 1076-2008 5.3.2.2: an index range within the index subtype is
-- compatible with it
entity index_range_ok1 is
  port(y : out bit);
end;
architecture rtl of index_range_ok1 is
  subtype idx is integer range 1 to 3;
  type t is array (idx range <>) of bit;
  constant c : t := "101";
  signal s : t(2 to 3) := "01";
begin
  y <= c(1);
  p1: assert c'left = 1 and c'right = 3;
  p2: assert s(3) = '1';
  p3: assert y = '1';
end;
