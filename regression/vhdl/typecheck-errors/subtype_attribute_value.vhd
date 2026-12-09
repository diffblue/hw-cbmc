-- IEEE 1076-2008 16.2.2: O'subtype denotes a type, and is not a value
entity subtype_attribute_value is
  port(i : in integer range 0 to 7; y : out integer range 0 to 7);
end;
architecture rtl of subtype_attribute_value is
begin
  y <= i'subtype;
end;
