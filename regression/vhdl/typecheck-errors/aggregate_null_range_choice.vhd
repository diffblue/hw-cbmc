-- IEEE 1076-2008 9.3.3.3: "a named association of an array aggregate is
-- allowed to have a choice that is not locally static, or likewise a
-- choice that is a null range, only if the aggregate includes a single
-- element association and this element association has a single
-- choice." VESTs tc2447.
entity aggregate_null_range_choice is
  port(o : out bit_vector(0 to 0));
end;
architecture rtl of aggregate_null_range_choice is
begin
  o <= (1 to 0 => '1', 0 => '0'); -- illegal: null range with another association
end;
