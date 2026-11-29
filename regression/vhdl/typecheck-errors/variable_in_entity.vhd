-- IEEE 1076-2008 3.2.3: entity_declarative_item includes a variable
-- declaration only in the form of a shared variable declaration;
-- 6.4.2.4: "a variable declaration that appears immediately within an
-- entity declaration ... shall be a shared variable declaration".
entity variable_in_entity is
  variable v : bit; -- illegal: must be a shared variable
end;
architecture rtl of variable_in_entity is
begin
end;
