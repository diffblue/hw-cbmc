-- IEEE 1076-1993 7.2.4: & is defined for one-dimensional array types
-- only, so "boolean & boolean" has no operator in VHDL-93. In IEEE
-- 1076-2008, 9.2.5 gives it type boolean_vector, and 10.9 forbids a
-- case expression of an array type whose element type is not a
-- character type. boolean_vector is not declared here, so the
-- concatenation is rejected. VESTs tc2059.
entity concatenation_boolean_case is
  port(a, b : in boolean; o : out bit);
end;
architecture rtl of concatenation_boolean_case is
begin
  process(a, b)
  begin
    case a & b is -- illegal: not a character array type
      when others => o <= '1';
    end case;
  end process;
end;
