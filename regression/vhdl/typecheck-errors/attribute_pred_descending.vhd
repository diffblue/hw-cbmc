-- IEEE 1076-2008 16.2.2: in a descending range, 'leftof is the
-- successor; there is none beyond the last value of the base type
entity attribute_pred_descending is
end;
architecture rtl of attribute_pred_descending is
  subtype countdown is integer range 7 downto 0;
  constant big : integer := 2147483647;
begin
  p1: assert countdown'leftof(big) = 0;
end;
