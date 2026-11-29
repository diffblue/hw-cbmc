-- IEEE 1076-2008 16.2.2: O'subtype denotes the subtype of an object,
-- including its constraint; it can be used wherever a type mark can.
entity subtype_attribute1 is
  port(i : in integer range 0 to 15; s : out integer range 0 to 15);
end;
architecture rtl of subtype_attribute1 is
  signal t : i'subtype;
  constant c : t'subtype := i'subtype'(5);
begin
  t <= i;
  s <= 0 when i > s'subtype'right else t;
  p1: assert t'subtype'left = 0;
  p2: assert t'subtype'right = 15;
  p3: assert t'high = 15;
  p4: assert c = 5;
end;
