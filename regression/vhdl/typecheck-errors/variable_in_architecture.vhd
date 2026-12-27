-- IEEE 1076-2008 3.3.2: block_declarative_item includes a variable
-- declaration only in the form of a shared variable declaration;
-- 6.4.2.4: "a variable declaration that appears immediately within a
-- ... architecture body ... shall be a shared variable declaration".
entity variable_in_architecture is
end;
architecture rtl of variable_in_architecture is
  variable v : bit; -- illegal: must be a shared variable or in a process
begin
end;
