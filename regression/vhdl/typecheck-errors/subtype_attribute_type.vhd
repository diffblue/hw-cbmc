-- IEEE 1076-2008 16.2.2: the prefix of 'subtype must denote an object,
-- not a type
entity subtype_attribute_type is
  port(y : out bit);
end;
architecture rtl of subtype_attribute_type is
  signal t : integer'subtype;
begin
  y <= '0';
end;
