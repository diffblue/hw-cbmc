-- IEEE 1076-2008 16.2.2: the prefix of 'element must be an array object
entity element_attribute_scalar is
  port(i : in integer range 0 to 7; y : out bit);
end;
architecture rtl of element_attribute_scalar is
  signal t : i'element;
begin
  y <= '0';
end;
