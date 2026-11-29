-- IEEE 1076-2008 10.9: "Each choice in a case statement alternative
-- shall be of the same type as the expression"; t'low is of type t, the
-- selector is an integer.
entity case_choice_other_type is
  port(a : in integer; o : out bit);
end;
architecture rtl of case_choice_other_type is
  type t is range 0 to 100;
begin
  process(a)
  begin
    case a is
      when t'low to 60 => o <= '1'; -- illegal: t'low is of type t
      when others => o <= '0';
    end case;
  end process;
end;
