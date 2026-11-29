-- IEEE 1076-2008 6.8: the simple name after "end component" shall
-- repeat the identifier of the component declaration
entity end_name_component1 is end;
architecture rtl of end_name_component1 is
  component sub
    port(i : in bit);
  end component wrong;
begin
end;
